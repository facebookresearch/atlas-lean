# Announcement Semantics

A semantics for APALC, GALC and CALC, for finite agents and countable atoms: a satisfaction
relation `M, D, s ⊨ φ` in the model `M` restricted to the worlds satisfying `D`, and a
satisfiability predicate, subject to the truth clauses of Galimullin and Kuijer (2023,
Definition 2.3). An embedded PALC formula is true as in PALC; negation and conjunction are
classical; `K_a φ` holds at `s` when `φ` holds at every world of the restriction that `a`
cannot distinguish from `s`; `C_G φ` holds when `φ` holds at every world reachable from `s` in
the restriction by steps of members of `G`; `[ψ]φ` holds when, if `ψ` holds at `s`, `φ` holds at
`s` in the restriction to the worlds satisfying `ψ`; `[!]φ` holds when `φ` holds after every true
announcement of a PALC formula; `[G]φ` holds when `φ` holds after every true joint announcement
of a profile of `G`; and `[⟨G⟩]φ` holds when for every profile of `G` there is a profile of the
other agents such that, if the first holds, the second holds and `φ` holds after both are
announced. Formulas of PALC keep their PALC truth values, empty profiles always hold, and
reachability by the empty group is identity. A formula is satisfiable when it is true at some
world of some model whose accessibility relations are equivalence relations; worlds range over
one universe, as in the existing satisfiability predicate for quantified announcements.
