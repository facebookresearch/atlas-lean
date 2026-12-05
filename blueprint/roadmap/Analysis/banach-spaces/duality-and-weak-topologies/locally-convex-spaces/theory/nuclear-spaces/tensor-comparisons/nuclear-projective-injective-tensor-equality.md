# Nuclear spaces have equal projective and injective tensor topologies

If E is nuclear and F Hausdorff locally convex over the same real or complex field, the projective and injective topologies on E tensor F agree. Their separated completions are therefore canonically isomorphic.

## Proof sketch

For factor seminorms p,r choose q≥p whose local E-map is nuclear, written sum_n lambda_n f_n tensor y_n. The tensor image has projective norm at most sum_n|lambda_n| times $epsilon_{q,r}(z)$, because ||(f_n tensor id)z|| is bounded by that injective seminorm. The norm-quotient comparison gives $pi_{p,r}≤C epsilon_{q,r}$. Combine this with the opposite comparison already proved.

## Depends on

- [Nuclear locally convex spaces](../nuclear-locally-convex-space.md)
- [Family](../../../family.md)
- [The injective tensor topology](../../../../../tensor-products/injective/injective-tensor-topology.md)

## Proof depends on

- [Summable rank-one series characterize nuclear maps](../operators/nuclear-map-series-characterization.md)
- [Projective seminorms descend to their norm quotients](../../../../../tensor-products/projective/projective-seminorm-norm-quotient-comparison.md)
- [The injective topology is coarser than the projective topology](../../../../../tensor-products/injective/injective-projective-tensor-comparison.md)

## Sources

- Alexandre Grothendieck, Produits tensoriels topologiques et espaces nucléaires, Memoirs of the American Mathematical Society16 (1955), fourth printing1966 — [source edition](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/PTT.pdf), ChapterII §2.1, Theorem6, pp.34–38, local nuclear and tensor-topology characterizations.
