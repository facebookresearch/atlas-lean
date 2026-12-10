# Theorem (Section 2.4): `k`-complete, `k`-faithful variation graphs are equivalent

If the
string graphs `G` and `G'` with string paths `π` and `π'` are variation-graph representations of
the strings `S` (`IsRepresentation G (vgExtension G) S π`,
`IsRepresentation G' (vgExtension G') S π'`) that are both `k`-complete and `k`-faithful, then
they reflect exactly the same common `m`-mers for every `m > 0`
(`Equivalent (vgExtension G) π (vgExtension G') π' S`). Reflection is aligned (`Reflects`,
derived); with the source's literal loose reflection the statement fails
(`not_looselyEquivalent_counterexample`).
