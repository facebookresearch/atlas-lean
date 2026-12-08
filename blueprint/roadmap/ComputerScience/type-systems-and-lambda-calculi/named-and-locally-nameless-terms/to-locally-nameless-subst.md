# The translation commutes with substitution

Assume that every finite set of names misses
some name. For named terms `m` and `r` and a name `x`, the translation of `m[x := r]`, CSLib's
capture-avoiding substitution of `r` for the free occurrences of `x` in `m`, is the locally
nameless substitution of the translation of `r` for `x` in the translation of `m`.
