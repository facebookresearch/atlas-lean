# Interference freedom of proof outlines

For each ordered pair of distinct indices `i`
and `j` in a finite family, if component `j` has command `actor`, every atomic action of
`actor` preserves component `i`'s postcondition and, if `i` is live, every assertion of its
current command. Preservation uses only states satisfying the assertion and the action's
own enabling set, and all terminating outcomes. A terminated component still has a protected
postcondition but contributes no actions or command assertions. An empty family or singleton
has no pairs to check. No local derivability is assumed. See Prensa Nieto,
*Hoare Logic for Parallel Programs*, §1.4, `OG_Hoare.interfree_aux` and `OG_Hoare.interfree`.
