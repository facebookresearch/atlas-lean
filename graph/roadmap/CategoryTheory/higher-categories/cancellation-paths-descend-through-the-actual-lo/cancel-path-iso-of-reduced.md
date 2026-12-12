# Cancel Path Iso of reduced

If `xs` is reduced, then for every cancellation path `p : CancelPath xs ys`, `cancelPathIso e p`
followed by the `eqToIso` along `ys = xs` (`p.eq_of_reduced h`) is the identity
`Iso.refl (loopWordValue e xs)`.
