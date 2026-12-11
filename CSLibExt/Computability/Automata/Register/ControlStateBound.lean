/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.DistanceExamples

/-!
# Constant input words give lower bounds on deterministic control states

On repetitions of a single data letter, a no-guessing automaton can only store its atom.
Every guard used in such a run is satisfied by the same total assignment of all registers.
Hence, in a deterministic machine, two transitions leaving the same control state on this
word must agree on their destination, even if other registers have since been filled.

A first acceptance at length `k` therefore requires `k + 1` distinct control states. For the
fixed-distance language of Klin, Lasota and Toruńczyk, *Nondeterministic and
co-Nondeterministic Implies Deterministic, for Data Languages* (FoSSaCS 2021, Example 5),
this distinguishes the valid `k`-register construction from its stated count of `k` control
states. The lower bound concerns control states and is independent of the number of registers.
-/

@[expose] public section

namespace Cslib.Automata.Register

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

/-- For a deterministic register automaton and a letter `p`, there is a function `f` on control
states such that every run on `p^n` from the configuration with control state `q` and all registers
empty ends in control state `f^[n] q`. -/
theorem RegisterAutomaton.exists_control_map_replicate (A : RegisterAutomaton M S Q r)
    (hd : A.IsDeterministic) (p : S × Atom) :
    ∃ f : Q → Q, ∀ (q : Q) (n : ℕ) (c : Config Q Atom r),
      A.Run (Config.init q) (List.replicate n p) c → c.state = f^[n] q := by
  classical
  let T (q q' : Q) := ∃ t ∈ A.rules, t.src = q ∧ t.label = p.1 ∧
    QFFormula.evalTotal M (fun _ => p.2) p.2 t.guard ∧ t.dst = q'
  have uniq {q u v : Q} (hu : T q u) (hv : T q v) : u = v := by
    obtain ⟨a, ha, hs, hl, hg, rfl⟩ := hu
    obtain ⟨b, hb, hs', hl', hg', rfl⟩ := hv
    exact (hd.2 a ha b hb (hs.trans hs'.symm) (hl.trans hl'.symm)
      ⟨fun _ => p.2, p.2, hg, hg'⟩).2
  let f (q : Q) := if h : ∃ q', T q q' then h.choose else q
  have hf {q q' : Q} (h : T q q') : f q = q' := by
    have hE : ∃ u, T q u := ⟨q', h⟩
    simp only [f, hE, ↓reduceDIte]
    exact uniq hE.choose_spec h
  have run (n : ℕ) (c d : Config Q Atom r)
      (hc : ∀ i, (c.regs i).getD p.2 = p.2) (hr : A.Run c (List.replicate n p) d) :
      d.state = f^[n] c.state := by
    induction n generalizing c with
    | zero => cases hr; rfl
    | succ n ih =>
      rw [List.replicate_succ] at hr
      rcases hr with _ | ⟨hs, hr'⟩
      obtain ⟨t, ht, hsrc, hl, hdst, hg, hregs⟩ := hs
      have hφ := hg.2
      rw [funext hc] at hφ
      have hnext := hf ⟨t, ht, hsrc, hl, hφ, hdst⟩
      rw [Function.iterate_succ_apply, hnext]
      apply ih _ _ hr'
      intro i
      rw [hregs]
      cases hu : t.store with
      | none => exact hc i
      | some j =>
        by_cases he : i = j
        · subst i; simp [Config.update]
        · simp [Config.update, Function.update_of_ne he, hc]
  exact ⟨f, fun q n c hr => run n (Config.init q) c (fun _ => rfl) hr⟩

/-- A deterministic register automaton with finitely many control states, whose shortest accepted
word of the form `p^n` (one letter `p` repeated) has length `k`, has at least `k + 1` control
states. This does not assume totality or any bound on its number of registers. -/
theorem RegisterAutomaton.succ_le_card_of_first_replicate [Finite Q]
    (A : RegisterAutomaton M S Q r) (hd : A.IsDeterministic) (p : S × Atom) (k : ℕ)
    (hk : List.replicate k p ∈ A.language)
    (hlt : ∀ n < k, List.replicate n p ∉ A.language) : k + 1 ≤ Nat.card Q := by
  obtain ⟨f, hf⟩ := A.exists_control_map_replicate hd p
  obtain ⟨q, hq, d, hr, ha⟩ := (A.mem_language_iff _).mp hk
  have hend : f^[k] q ∈ A.accept := hf q k d hr ▸ ha
  have hbefore (i : ℕ) (hi : i < k) : f^[i] q ∉ A.accept := by
    intro hacc
    have split := List.replicate_add i (k - i) p
    rw [Nat.add_sub_of_le hi.le] at split
    rw [split] at hr
    obtain ⟨c, hc, _⟩ := RegisterAutomaton.run_append_iff.mp hr
    exact hlt i hi ((A.mem_language_iff _).mpr ⟨q, hq, c, hc, (hf q i c hc).symm ▸ hacc⟩)
  have distinct (i j : Fin (k + 1)) (hij : i.val < j.val) : f^[i.val] q ≠ f^[j.val] q := by
    intro eq
    have h := congrArg (f^[k - j.val]) eq
    change f^[k - j.val] (f^[i.val] q) = f^[k - j.val] (f^[j.val] q) at h
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega)] at h
    exact hbefore (k - j.val + i.val) (by omega) (h.symm ▸ hend)
  have hinj : Function.Injective (fun i : Fin (k + 1) => f^[i.val] q) := by
    intro i j h
    rcases lt_trichotomy i.val j.val with hl | he | hg
    · exact (distinct i j hl h).elim
    · exact Fin.ext he
    · exact (distinct j i hg h.symm).elim
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj

/-- For `k ≥ 2`, every deterministic register automaton with finitely many control states that
recognizes `kthLastEqLast k` (Example 5) has at least `k + 1` control states, whatever its number
of registers, given any letter `p` of the alphabet. -/
theorem succ_le_card_dra_kthLastEqLast [Finite Q] (p : S × Atom) {k : ℕ} (hk : 2 ≤ k)
    (A : RegisterAutomaton M S Q r) (hd : A.IsDeterministic) (hL : A.language = kthLastEqLast k) :
    k + 1 ≤ Nat.card Q := by
  apply A.succ_le_card_of_first_replicate hd p k
  · rw [hL, kthLastEqLast, mem_kthLastRel_iff_getElem hk]
    exact ⟨by simp, by simp⟩
  · intro n hn
    rw [hL, kthLastEqLast, mem_kthLastRel_iff_getElem hk]
    rintro ⟨hlen, _⟩
    simp only [List.length_replicate] at hlen
    omega

end Cslib.Automata.Register
