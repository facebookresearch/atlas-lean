/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.AddSub

/-!
# Offline memory checking with timestamps

Each access consumes a reported `(address, value, timestamp)` and produces a new entry at the
same address. Initialization produces one entry per cell and the final snapshot consumes one
entry per cell. The checker balances these multisets, not sets. The global check uses the
execution index to date each write and rejects reads at or after that write's timestamp. A
second check dates writes one later than the reported read; it forgets execution order. It
certifies values in a read-only trace, but not read correctness in a read/write trace.

## References

* Arasu Arun, Srinath Setty, and Justin Thaler, *Jolt: SNARKs for Virtual Machines via Lookups*,
  EUROCRYPT 2024, Sections 2.3 and 3.2, pp. 15–16 and 19–20 (offline checking and the CPU step
  counter).
* Manuel Blum, Will Evans, Peter Gemmell, Sampath Kannan, and Moni Naor, *Checking the Correctness
  of Memories*, Algorithmica 12 (1994), pp. 225–244 (the memory checking problem).
* Srinath Setty, Justin Thaler, and Riad Wahby, *Unlocking the Lookup Singularity with Lasso*,
  EUROCRYPT 2024, Section 3.1, Lemma 2 and footnote 13 (per-cell counters and their use in Spark).
  Here timestamps are natural numbers rather than field elements, so they never wrap around.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.OfflineMemoryChecking

variable {Addr Val : Type*} [Fintype Addr] {T : ℕ}

local notation "bag" => Finset.univ.val.map

/-- **Offline memory checking with a global clock.** For `T` steps indexed by `Fin T`, the read
`rd s` and write `wr s` share address `addr s`. The trusted write time is `s.val + 1`; every
reported read time is strictly smaller. The multiset of initial entries `(a, init a, 0)` plus the
writes equals the multiset of reads plus the final entries. Initialization and the final snapshot
cover every address of the finite memory, including untouched addresses; zero steps leaves just
the equality of the snapshots. The global write clock is as in Jolt, Section 3.2. -/
def Accepts (init : Addr → Val) (addr : Fin T → Addr) (rd : Fin T → Val × ℕ)
    (wr : Fin T → Val) (final : Addr → Val × ℕ) : Prop :=
  (∀ s, (rd s).2 < s.val + 1) ∧
    bag (fun a => (a, init a, 0)) + bag (fun s => (addr s, wr s, s.val + 1)) =
      bag (fun s => (addr s, rd s)) + bag (fun a => (a, final a))

/-- **Global balance by counts.** For decidable address and value equality, the global check
accepts exactly when each read predates its step's write and, for every triple `x`, its number of
initial and written occurrences equals its number of read and final occurrences. -/
theorem accepts_iff_counts [DecidableEq Addr] [DecidableEq Val]
    (init : Addr → Val) (addr : Fin T → Addr) (rd : Fin T → Val × ℕ)
    (wr : Fin T → Val) (final : Addr → Val × ℕ) :
    Accepts init addr rd wr final ↔
      (∀ s, (rd s).2 < s.val + 1) ∧ ∀ x : Addr × Val × ℕ,
        (bag (fun a => (a, init a, 0))).count x +
          (bag (fun s => (addr s, wr s, s.val + 1))).count x =
        (bag (fun s => (addr s, rd s))).count x + (bag (fun a => (a, final a))).count x := by
  rw [Accepts, Multiset.ext]
  simp only [Multiset.count_add]

/-- **Offline memory checking with local counters.** At each access, date the write one later than
that access's claimed read timestamp, instead of using the step index. Check the same multiset
balance as in the global checker. No constraint compares the read timestamp with the step index. -/
def AcceptsLocal (init : Addr → Val) (addr : Fin T → Addr) (rd : Fin T → Val × ℕ)
    (wr : Fin T → Val) (final : Addr → Val × ℕ) : Prop :=
  bag (fun a => (a, init a, 0)) + bag (fun s => (addr s, wr s, (rd s).2 + 1)) =
    bag (fun s => (addr s, rd s)) + bag (fun a => (a, final a))

/-- **Local balance by counts.** For decidable address and value equality, the local check
accepts exactly when every triple's number of initial and written occurrences equals its number
of read and final occurrences. Each write is dated one after its own read. -/
theorem acceptsLocal_iff_counts [DecidableEq Addr] [DecidableEq Val]
    (init : Addr → Val) (addr : Fin T → Addr) (rd : Fin T → Val × ℕ)
    (wr : Fin T → Val) (final : Addr → Val × ℕ) :
    AcceptsLocal init addr rd wr final ↔ ∀ x : Addr × Val × ℕ,
      (bag (fun a => (a, init a, 0))).count x +
        (bag (fun s => (addr s, wr s, (rd s).2 + 1))).count x =
      (bag (fun s => (addr s, rd s))).count x + (bag (fun a => (a, final a))).count x := by
  rw [AcceptsLocal, Multiset.ext]
  simp only [Multiset.count_add]

/-- **Local counters forget execution order.** Reindexing the paired read/write accesses by any
permutation leaves the local check unchanged, keeping the initial and final snapshots fixed. -/
theorem acceptsLocal_reindex (init : Addr → Val) (addr : Fin T → Addr) (rd : Fin T → Val × ℕ)
    (wr : Fin T → Val) (final : Addr → Val × ℕ) (e : Equiv.Perm (Fin T)) :
    AcceptsLocal init (addr ∘ e) (rd ∘ e) (wr ∘ e) final ↔
      AcceptsLocal init addr rd wr final := by
  unfold AcceptsLocal
  have h (f : Fin T → Addr × Val × ℕ) :
      Multiset.map (f ∘ e) Finset.univ.val = Multiset.map f Finset.univ.val := by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  simpa only [Function.comp_apply] using
    Iff.of_eq (congrArg₂ (fun writes reads =>
      bag (fun a => (a, init a, 0)) + writes = reads + bag (fun a => (a, final a)))
      (h fun s => (addr s, wr s, (rd s).2 + 1)) (h fun s => (addr s, rd s)))

private theorem readOnly_entry_value {init : Addr → Val} {addr : Fin T → Addr}
    {rd : Fin T → Val × ℕ} {final : Addr → Val × ℕ}
    (h : AcceptsLocal init addr rd (fun s => (rd s).1) final) (a : Addr) (v : Val) :
    ∀ t, (a, v, t) ∈ bag (fun s => (addr s, rd s)) + bag (fun a => (a, final a)) → v = init a := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    classical
    intro hm
    have hcount := (acceptsLocal_iff_counts ..).mp h (a, v, t)
    rw [← Multiset.count_add, ← Multiset.count_add] at hcount
    have hsource := Multiset.count_pos.mp (hcount ▸ Multiset.count_pos.mpr hm)
    rcases Multiset.mem_add.mp hsource with hi | hw
    · obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp hi
      have ha : b = a := congrArg Prod.fst hb
      have hv : init b = v := congrArg (fun p => p.2.1) hb
      simpa only [ha] using hv.symm
    · obtain ⟨s, _, hs⟩ := Multiset.mem_map.mp hw
      have ha : addr s = a := congrArg Prod.fst hs
      have hv : (rd s).1 = v := congrArg (fun p => p.2.1) hs
      have ht : (rd s).2 + 1 = t := congrArg (fun p => p.2.2) hs
      exact ih (rd s).2 (by omega) (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr
        ⟨s, Finset.mem_val.mpr (Finset.mem_univ _), by simp [← ha, ← hv]⟩)))

/-- **Local counters suffice for read-only values.** If every write returns exactly the value
reported by its read, an accepted trace can contain only initial values of the respective cells,
both in the reads and in the final snapshot. This does not certify the order of accesses. -/
theorem readOnly_values {init : Addr → Val} {addr : Fin T → Addr} {rd : Fin T → Val × ℕ}
    {final : Addr → Val × ℕ} (h : AcceptsLocal init addr rd (fun s => (rd s).1) final) :
    (∀ s, (rd s).1 = init (addr s)) ∧ ∀ a, (final a).1 = init a := by
  refine ⟨fun s => readOnly_entry_value h _ _ (rd s).2 ?_,
    fun a => readOnly_entry_value h _ _ (final a).2 ?_⟩
  · exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr
      ⟨s, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩))
  · exact Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr
      ⟨a, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩))

/-- **Local counters cannot certify read/write order.** There is a two-step trace at a single
address, initialized to zero, that passes the local check even though its first read reports a
nonzero value. This same trace fails the global check. -/
theorem local_counters_do_not_certify_writes :
    ∃ (rd : Fin 2 → ℕ × ℕ) (wr : Fin 2 → ℕ) (final : Unit → ℕ × ℕ),
      AcceptsLocal (fun _ => 0) (fun _ => ()) rd wr final ∧
      (rd 0).1 ≠ 0 ∧ ¬ Accepts (fun _ => 0) (fun _ => ()) rd wr final := by
  refine ⟨fun s => if s = 0 then (1, 1) else (0, 0),
    fun s => if s = 0 then 2 else 1, fun _ => (2, 2), ?_, ?_, ?_⟩
  · rw [acceptsLocal_iff_counts]
    simp_rw [← Multiset.count_add]
    rw [← Multiset.ext]
    decide
  · decide
  · intro h
    have hfirst := ((accepts_iff_counts ..).mp h).1 0
    exact (by decide : ¬ (1 : ℕ) < (0 : Fin 2).val + 1) hfirst

end Cslib.Crypto.Protocols.OfflineMemoryChecking
