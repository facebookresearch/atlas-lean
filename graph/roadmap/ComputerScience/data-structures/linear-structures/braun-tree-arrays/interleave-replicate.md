# Interleave replicate

Interleaving two constant lists with the same repeated value `x`
is the constant list of `x`s: `List.interleave (List.replicate a x)
(List.replicate b x) = List.replicate (a + b) x`. The same value on
both sides is essential: interleaving `[1, 1]` with `[2, 2]` is not
constant.
