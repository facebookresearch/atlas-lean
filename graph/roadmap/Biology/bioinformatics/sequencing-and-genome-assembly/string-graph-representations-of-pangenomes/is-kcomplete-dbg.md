# Proposition (Section 2.3), `k`-completeness

If `G` is a de Bruijn graph of length `k`
(`G.IsDeBruijn k`) and `G` with string paths `π` represents the strings `S` with the de Bruijn
extension (`IsRepresentation G (dbgExtension G k) S π`), then the representation is `k`-complete
(`IsKComplete (dbgExtension G k) S π k`).
