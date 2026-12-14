# Del Min

Delete the stored root and combine its children in two passes, for
`[LinearOrder α]`: `delMin none = none` and
`delMin (some (.mk x hs)) = pass2 (pass1 hs)` for every `x` and `hs`.
The definition has no invariant premise and does not itself assert that
the discarded `x` is least.
