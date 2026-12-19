# Jet Comonad

The comonad `(ExponentiableMorphism.pullbackPushforwardAdj η).toComonad` on `Over A`. Its
functor is `jetBundle η`, its counit is the counit of `pullback η ⊣ pushforward η`, and its
comultiplication at `E` is `pullback η` applied to the unit of that adjunction at
`pushforward η E`.
