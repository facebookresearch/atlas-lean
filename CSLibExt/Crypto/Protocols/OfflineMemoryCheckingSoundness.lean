/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.OfflineMemoryChecking
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-!
# Multiset equality certifies read-correctness of memory

For offline memory checking with a global clock (`OfflineMemoryChecking.Accepts`), the check
accepts a run exactly when every read returns the latest entry of its cell, the value and time of
the latest earlier write or the initial entry, and the final snapshot holds the latest entry of
every cell.

## Main definitions

* `OfflineMemoryChecking.latestEntry`: the latest entry of a cell after the first `n` steps.

## Main results

* `OfflineMemoryChecking.accepts_iff_latestEntry`: the theorem.

## Implementation notes

The proof compares, after the first `n` steps, the multiset of entries produced (the initial
entries and the writes so far) with the multiset of entries consumed (the reads so far) plus the
current entries of all cells. They are equal when the reads so far return latest entries, by
induction on `n`. At a step `n`, the read cannot consume a later write, whose time exceeds the read
time, so it consumes a current entry: the latest entry of its cell.

## References

* [A. Arun, S. Setty and J. Thaler, *Jolt: SNARKs for Virtual Machines via Lookups* (Section 3.2,
  p. 15)][arun2023jolt]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.OfflineMemoryChecking

variable {Addr Val : Type*} {T : ℕ}

/-- **Latest entry of a memory cell.** Consider a memory whose cells start with initial values
$\mathrm{init}(a)$ at time $0$, and a run of $T$ steps, numbered $s = 0, \dots, T - 1$, in which
step $s$ writes the value $\mathrm{wr}(s)$ to the cell $\mathrm{addr}(s)$ at time $s + 1$. For a
cell $a$ and a number $n$, the latest entry of $a$ after the first $n$ steps, the steps $s < n$,
is $(\mathrm{wr}(s), s + 1)$ for the latest step $s < n$ with $\mathrm{addr}(s) = a$, and
$(\mathrm{init}(a), 0)$ if there is no such step.

Source: [A. Arun, S. Setty and J. Thaler, *Jolt: SNARKs for Virtual Machines via Lookups*
(Section 3.2, p. 15)][arun2023jolt], where a read reports the value and time of the most recent
write to its location. The initial entry $(\mathrm{init}(a), 0)$ is not from the source: it is the
convention of offline memory checking with a global clock, whose initial entries have time $0$. -/
def latestEntry [DecidableEq Addr] (init : Addr → Val) (addr : Fin T → Addr) (wr : Fin T → Val)
    (n : ℕ) (a : Addr) : Val × ℕ :=
  let S := Finset.univ.filter fun s : Fin T => s.val < n ∧ addr s = a
  if h : S.Nonempty then (wr (S.max' h), (S.max' h).val + 1) else (init a, 0)

section Proofs

variable [DecidableEq Addr] (init : Addr → Val) (addr : Fin T → Addr) (wr : Fin T → Val)

-- The latest entry depends only on which steps accessing the cell come before `n`.
private theorem latestEntry_congr {n m : ℕ} {a : Addr}
    (h : ∀ s : Fin T, addr s = a → (s.val < n ↔ s.val < m)) :
    latestEntry init addr wr n a = latestEntry init addr wr m a := by
  have hS : (Finset.univ.filter fun s : Fin T => s.val < n ∧ addr s = a) =
      Finset.univ.filter fun s : Fin T => s.val < m ∧ addr s = a := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hs => ⟨(h s hs.2).1 hs.1, hs.2⟩, fun hs => ⟨(h s hs.2).2 hs.1, hs.2⟩⟩
  simp only [latestEntry]
  rw [hS]

-- Before any step, every cell holds its initial entry.
private theorem latestEntry_zero (a : Addr) : latestEntry init addr wr 0 a = (init a, 0) := by
  have hS : (Finset.univ.filter fun s : Fin T => s.val < 0 ∧ addr s = a) = ∅ := by
    ext s
    simp
  simp only [latestEntry]
  rw [hS]
  simp

-- Step `n` overwrites its cell with its write and leaves the other cells unchanged.
private theorem latestEntry_succ (n : ℕ) (hn : n < T) :
    latestEntry init addr wr (n + 1) =
      Function.update (latestEntry init addr wr n) (addr ⟨n, hn⟩) (wr ⟨n, hn⟩, n + 1) := by
  funext a
  by_cases ha : a = addr ⟨n, hn⟩
  · subst ha
    rw [Function.update_self]
    set S := Finset.univ.filter fun s : Fin T => s.val < n + 1 ∧ addr s = addr ⟨n, hn⟩ with hSdef
    have hmem : (⟨n, hn⟩ : Fin T) ∈ S := by simp [hSdef]
    have hne : S.Nonempty := ⟨_, hmem⟩
    have hmax : S.max' hne = ⟨n, hn⟩ := by
      refine le_antisymm (Finset.max'_le _ _ _ fun s hs => ?_) (Finset.le_max' _ _ hmem)
      rw [hSdef, Finset.mem_filter] at hs
      exact Fin.le_iff_val_le_val.2 (by simp only; omega)
    simp only [latestEntry]
    rw [← hSdef, dite_eq_left hne, hmax]
  · rw [Function.update_of_ne ha]
    refine latestEntry_congr init addr wr fun s hs => ⟨fun h => ?_, fun h => by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact h
    · have hs' : s = ⟨n, hn⟩ := Fin.ext h
      exact absurd (by rw [← hs, hs']) ha

-- The time of the latest entry after `n` steps is at most `n`.
private theorem latestEntry_snd_le (n : ℕ) (a : Addr) : (latestEntry init addr wr n a).2 ≤ n := by
  simp only [latestEntry]
  split_ifs with h
  · have := Finset.max'_mem _ h
    rw [Finset.mem_filter] at this
    simp only
    omega
  · exact Nat.zero_le n

-- Overwriting the entry of one cell in the multiset of all current entries.
private theorem map_update {β : Type*} [Fintype Addr] (f : Addr → β) (x : Addr) (y : β) :
    Finset.univ.val.map (fun a => (a, f a)) + {(x, y)} =
      {(x, f x)} + Finset.univ.val.map (fun a => (a, Function.update f x y a)) := by
  have hu : (Finset.univ : Finset Addr).val = x ::ₘ (Finset.univ.erase x).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase x _),
      Finset.insert_erase (Finset.mem_univ x)]
  have hm : (Finset.univ.erase x).val.map (fun a => (a, Function.update f x y a)) =
      (Finset.univ.erase x).val.map (fun a => (a, f a)) :=
    Multiset.map_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [hu, Multiset.map_cons, Multiset.map_cons, Function.update_self, hm,
    ← Multiset.singleton_add, ← Multiset.singleton_add]
  abel

-- The steps before `n + 1` are those before `n` and step `n`.
private theorem filter_lt_succ (n : ℕ) (hn : n < T) :
    (Finset.univ.filter fun s : Fin T => s.val < n + 1).val =
      ⟨n, hn⟩ ::ₘ (Finset.univ.filter fun s : Fin T => s.val < n).val := by
  have h : (Finset.univ.filter fun s : Fin T => s.val < n + 1) =
      insert ⟨n, hn⟩ (Finset.univ.filter fun s : Fin T => s.val < n) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [h, Finset.insert_val_of_notMem (by simp)]

-- If the reads before `n` return latest entries, the initial entries and the writes before `n`
-- are the reads before `n` and the latest entries of all cells after `n` steps.
private theorem balance [Fintype Addr] (rd : Fin T → Val × ℕ) :
    ∀ n ≤ T, (∀ s : Fin T, s.val < n → rd s = latestEntry init addr wr s.val (addr s)) →
      Finset.univ.val.map (fun a => (a, init a, 0)) +
          (Finset.univ.filter fun s : Fin T => s.val < n).val.map
            (fun s => (addr s, wr s, s.val + 1)) =
        (Finset.univ.filter fun s : Fin T => s.val < n).val.map (fun s => (addr s, rd s)) +
          Finset.univ.val.map (fun a => (a, latestEntry init addr wr n a)) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    have h0 : (Finset.univ.filter fun s : Fin T => s.val < 0) = ∅ := by
      ext s
      simp
    simp only [h0, Finset.empty_val, Multiset.map_zero, add_zero, zero_add, latestEntry_zero]
  | succ n ih =>
    intro hn hrd
    have ih' := ih (by omega) fun s hs => hrd s (by omega)
    have hr : rd ⟨n, hn⟩ = latestEntry init addr wr n (addr ⟨n, hn⟩) := hrd ⟨n, hn⟩ (by simp)
    have hu := map_update (latestEntry init addr wr n) (addr ⟨n, hn⟩) (wr ⟨n, hn⟩, n + 1)
    rw [← latestEntry_succ init addr wr n hn] at hu
    rw [filter_lt_succ n hn, Multiset.map_cons, Multiset.map_cons, hr, ← Multiset.singleton_add,
      ← Multiset.singleton_add]
    calc Finset.univ.val.map (fun a => (a, init a, 0)) +
          ({(addr ⟨n, hn⟩, wr ⟨n, hn⟩, n + 1)} +
            (Finset.univ.filter fun s : Fin T => s.val < n).val.map
              (fun s => (addr s, wr s, s.val + 1)))
        = (Finset.univ.val.map (fun a => (a, init a, 0)) +
            (Finset.univ.filter fun s : Fin T => s.val < n).val.map
              (fun s => (addr s, wr s, s.val + 1))) + {(addr ⟨n, hn⟩, wr ⟨n, hn⟩, n + 1)} := by
          abel
      _ = (Finset.univ.filter fun s : Fin T => s.val < n).val.map (fun s => (addr s, rd s)) +
            (Finset.univ.val.map (fun a => (a, latestEntry init addr wr n a)) +
              {(addr ⟨n, hn⟩, wr ⟨n, hn⟩, n + 1)}) := by
          rw [ih']
          abel
      _ = _ := by
          rw [hu]
          abel

end Proofs

/-- **Multiset equality certifies read-correctness of memory.** Consider a memory with a finite
set of cells, initial values $\mathrm{init}(a)$, and a run of $T$ steps, numbered
$s = 0, \dots, T - 1$. Step $s$ reads the cell $\mathrm{addr}(s)$, which returns a value and a
time $\mathrm{rd}(s)$, and writes the value $\mathrm{wr}(s)$ back to that cell with the time
$s + 1$; at the end, $\mathrm{final}(a)$ is the value and time of cell $a$. Offline memory
checking with a global clock accepts when every read time is at most $s$ and the multiset of the
initial entries $(a, \mathrm{init}(a), 0)$ and the writes
$(\mathrm{addr}(s), \mathrm{wr}(s), s + 1)$ equals the multiset of the reads
$(\mathrm{addr}(s), \mathrm{rd}(s))$ and the final entries $(a, \mathrm{final}(a))$. It accepts
exactly when every read $\mathrm{rd}(s)$ returns the latest entry of its cell after the steps
before $s$, the value and time of the latest earlier write to that cell or its initial entry, and
every final entry is the latest entry of its cell after all $T$ steps. For $T = 0$ there are no
reads, and the check accepts exactly when every final entry is the initial entry with time $0$.
In particular, an honest memory, which answers every read with the latest entry of the cell and
whose final snapshot holds the latest entries, is accepted.

Source: [A. Arun, S. Setty and J. Thaler, *Jolt: SNARKs for Virtual Machines via Lookups*
(Section 3.2, p. 15)][arun2023jolt], where the check is said to pass only if every read is
consistent with the latest write; the converse, the final-snapshot clause and the proof are
derived here. -/
theorem accepts_iff_latestEntry [Fintype Addr] [DecidableEq Addr] (init : Addr → Val)
    (addr : Fin T → Addr) (rd : Fin T → Val × ℕ) (wr : Fin T → Val) (final : Addr → Val × ℕ) :
    Accepts init addr rd wr final ↔
      (∀ s, rd s = latestEntry init addr wr s.val (addr s)) ∧
        ∀ a, final a = latestEntry init addr wr T a := by
  have hall : (Finset.univ.filter fun s : Fin T => s.val < T) = Finset.univ := by
    ext s
    simp
  constructor
  · rintro ⟨hts, heq⟩
    dsimp only at heq
    -- Every read returns the latest entry of its cell, by strong induction on the step.
    have hrd : ∀ n (s : Fin T), s.val = n → rd s = latestEntry init addr wr s.val (addr s) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hs
        subst hs
        have hbal := balance init addr wr rd s.val s.isLt.le fun s' hs' => ih s'.val hs' s' rfl
        -- Split the writes and the reads into those before step `s` and the others.
        have hsplit : ∀ {γ : Type _} (g : Fin T → γ), Finset.univ.val.map g =
            (Finset.univ.filter fun s' : Fin T => s'.val < s.val).val.map g +
              (Finset.univ.filter fun s' : Fin T => ¬ s'.val < s.val).val.map g := by
          intro γ g
          rw [← Multiset.map_add, Finset.filter_val, Finset.filter_val, Multiset.filter_add_not]
        rw [hsplit (fun s' => (addr s', wr s', s'.val + 1)),
          hsplit (fun s' => (addr s', rd s')), ← add_assoc, hbal] at heq
        have hrest : Finset.univ.val.map (fun a => (a, latestEntry init addr wr s.val a)) +
            (Finset.univ.filter fun s' : Fin T => ¬ s'.val < s.val).val.map
              (fun s' => (addr s', wr s', s'.val + 1)) =
            (Finset.univ.filter fun s' : Fin T => ¬ s'.val < s.val).val.map
                (fun s' => (addr s', rd s')) +
              Finset.univ.val.map (fun a => (a, final a)) := by
          rw [add_assoc, add_assoc] at heq
          exact add_left_cancel heq
        have hin : (addr s, rd s) ∈
            Finset.univ.val.map (fun a => (a, latestEntry init addr wr s.val a)) +
              (Finset.univ.filter fun s' : Fin T => ¬ s'.val < s.val).val.map
                (fun s' => (addr s', wr s', s'.val + 1)) := by
          rw [hrest]
          exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map.2 ⟨s, by simp, rfl⟩))
        rcases Multiset.mem_add.1 hin with h | h
        · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
          rw [Prod.mk.injEq] at ha
          rw [← ha.2, ha.1]
        · -- A later write has a time above the read time.
          obtain ⟨s', hs', he⟩ := Multiset.mem_map.1 h
          rw [Finset.mem_val, Finset.mem_filter] at hs'
          have ht := congrArg (fun x => x.2.2) he
          simp only at ht
          have := hts s
          omega
    refine ⟨fun s => hrd s.val s rfl, ?_⟩
    -- With every read correct, the final snapshot is the multiset of the latest entries.
    have hbal := balance init addr wr rd T le_rfl fun s _ => hrd s.val s rfl
    rw [hall] at hbal
    rw [hbal] at heq
    have hfin := add_left_cancel heq
    intro a
    have hin : (a, final a) ∈ Finset.univ.val.map (fun a => (a, latestEntry init addr wr T a)) := by
      rw [hfin]
      exact Multiset.mem_map.2 ⟨a, by simp, rfl⟩
    obtain ⟨a', -, ha'⟩ := Multiset.mem_map.1 hin
    rw [Prod.mk.injEq] at ha'
    rw [← ha'.2, ha'.1]
  · rintro ⟨hrd, hfinal⟩
    refine ⟨fun s => ?_, ?_⟩
    · rw [hrd s]
      exact Nat.lt_succ_of_le (latestEntry_snd_le init addr wr s.val (addr s))
    · have hbal := balance init addr wr rd T le_rfl fun s _ => hrd s
      rw [hall] at hbal
      dsimp only
      rw [hbal]
      congr 1
      exact Multiset.map_congr rfl fun a _ => by rw [hfinal a]

end Cslib.Crypto.Protocols.OfflineMemoryChecking
