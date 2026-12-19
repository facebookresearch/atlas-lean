# Jet Bundle Base Change hom app counit

For a pullback square `h : IsPullback i η' η g` and `E : Over A`, the base change
`jetBundleBaseChange h` respects the counits of `jetComonad η` and `jetComonad η'`:
`(jetBundleBaseChange h).hom.app E ≫ (jetComonad η').ε.app ((Over.pullback i).obj E) =
(Over.pullback i).map ((jetComonad η).ε.app E)`.
