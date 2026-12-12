# Stability of a set for the uncontrolled SIR model

`A` is `ε`-`δ` stable for
`Ṡ = -R̄ S I`, `İ = R̄ S I - I` with `R̄ = Rmax`: for every `ε > 0` there is `δ > 0` such that every
solution (`IsSolution 1 1 (fun _ => Rmax) S I`) starting in `stateSpace` at distance less than
`δ` from `A` stays at distance less than `ε` from `A` for all `τ ≥ 0`. Distances are those of
`ℝ × ℝ`, the maximum of the coordinate distances; being at distance less than `δ` from `A` means
lying in `thickening δ A`.

## Sources

- J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González, *Minimizing the epidemic final size while containing the infected peak prevalence in SIR systems*, arXiv:2111.05652v1 (2021), Appendix 1, Definition 5.3.
