# Proposition (Section 2.3), uniqueness up to isomorphism

If `G` and `G'` are de Bruijn
graphs of length `k` (`G.IsDeBruijn k`, `G'.IsDeBruijn k`) and `G` with string paths `π` and `G'`
with string paths `π'` both represent the strings `S` with the de Bruijn extensions
(`IsRepresentation G (dbgExtension G k) S π`, `IsRepresentation G' (dbgExtension G' k) S π'`),
then some bijection `e : V ≃ V'` preserves labels (`G'.label (e v) = G.label v` for every `v`)
and edges (`G'.Adj (e v) (e w) ↔ G.Adj v w` for all `v`, `w`) and maps each string path to the
other (`π' i = (π i).map e` for every `i`).
