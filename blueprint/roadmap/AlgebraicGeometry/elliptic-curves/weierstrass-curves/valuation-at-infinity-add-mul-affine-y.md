# The pole order of `p(x) + q(x) y` at infinity

Let `W` be a Weierstrass curve over a field
`F` and let `p, q ∈ F[x]`. The valuation at the point at infinity of `f = p(x) + q(x) y ∈ A_W` is
the maximum of `exp (2 deg p)` (read as `0` when `p = 0`) and `exp (2 deg q + 3)` (read as `0`
when `q = 0`). Since `v_O = exp (-ord_O)`, for `f ≠ 0` this is
`ord_O f = -max (2 deg p, 2 deg q + 3)` with `deg 0 = -∞`: the two terms have orders of different
parity. The source assumes `Δ_W ≠ 0`, which is not used.

Deduced here from `ord_O x = -2` and `ord_O y = -3`; J. S. Milne, *Elliptic Curves*, second
edition, World Scientific, 2021, author's version <https://jmilne.org/math/Books/EC2.pdf>,
Chapter II, §1, p. 47, gives the bases `{1, x}` and `{1, x, y}` of `L(2[O])` and `L(3[O])` for a
nonsingular curve, not this statement in all degrees.
