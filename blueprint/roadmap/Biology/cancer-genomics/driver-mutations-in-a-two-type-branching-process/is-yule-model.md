# Probabilistic model of the discrete-time Yule process with mutations

For a measure `P`
on `Ω`, a mutational mean `μ : ℝ≥0`, choices `C j : Ω → Fin (j + 1)` (the index of the cell that
divides at step `j`) and mutation counts `U (j, b) : Ω → ℕ` (the new mutations of daughter `b` of
the division at step `j`), `IsYuleModel P μ C U` asks for the following fields:

* every `C j` and every `U s` is measurable;
* `P.real (C j ⁻¹' {a}) = 1 / (j + 1)` for every step `j` and every `a : Fin (j + 1)`;
* the family `C` is mutually independent under `P`;
* every `U s` has law `poissonMeasure μ` under `P`;
* the family `U` is mutually independent under `P`;
* the vector `(C j)_j` is independent of the vector `(U s)_s` under `P`.

## Sources

- C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results, subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process” and Division distribution subsection (preprint arXiv:2309.06355v3, Model and Results, Division distribution).
