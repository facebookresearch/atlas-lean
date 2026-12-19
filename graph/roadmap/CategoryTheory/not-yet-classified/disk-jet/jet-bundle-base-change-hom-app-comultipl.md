# Jet Bundle Base Change hom app comultiplication

For a pullback square `h : IsPullback i η' η g` and `E : Over A`, the base change
`jetBundleBaseChange h` respects the comultiplications of `jetComonad η` and `jetComonad η'`:
writing `β = (jetBundleBaseChange h).hom`,
`β.app E ≫ (jetComonad η').δ.app ((Over.pullback i).obj E) =
(Over.pullback i).map ((jetComonad η).δ.app E) ≫ β.app ((jetBundle η).obj E) ≫
(jetBundle η').map (β.app E)`.
