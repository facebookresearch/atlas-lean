# A fixed-point-free homeomorphism with Lefschetz number one

Compactness and connectedness do not suffice for the [Lefschetz fixed-point theorem](README.md), even if the total dimension of ordinary real singular homology is finite. A spiral whose two ends accumulate on different circles gives a planar counterexample.

Let $C_a=\{z\in\mathbb C:|z|=a\}$ and set

$$\gamma(u)=(2+\tanh u)e^{iu},\qquad Y=C_1\cup\gamma(\mathbb R)\cup C_3.$$

The radius increases strictly from $1$ to $3$ along the spiral, so it recovers the parameter by $u=\operatorname{artanh}(|z|-2)$. The spiral is therefore a copy of the line. At an interior limiting radius the parameter has a finite limit, while at either end every angular phase occurs along $u=\theta+2\pi k$ as $k$ tends to the corresponding infinity. Thus $Y$ is the closure of the spiral. It is closed and bounded in the plane, hence compact, and it is connected as the closure of a connected set.

It has **three path components**. If a path met both the spiral and a limiting circle, consider an interval component of the times at interior radii, ending at a time on a limiting circle (reverse the path if necessary). Along this interval the continuous spiral parameter tends to signed infinity at the endpoint. Arbitrarily near the endpoint it crosses values of phase $0$ and of phase $\pi$, by the intermediate value theorem. The angular coordinate of the path thus cannot be continuous there. Nor can a path join the two circles without crossing an interior radius. Each of the three pieces is itself path connected.

Each singular simplex lies in a single path component and all its faces remain there. Consequently the singular chains split into three chain complexes even though the path components are not all open. The two circles contribute a copy of $\mathbb R$ each in degrees zero and one; the contractible line contributes one in degree zero only. The ordinary real [singular homology groups](../../homology-cohomology/singular-homology-functor.md) are therefore $H_0(Y)=\mathbb R^3$, $H_1(Y)=\mathbb R^2$, and zero in all higher degrees. This is a singular-chain calculation on $Y$, not a cell structure on the spiral closure.

Slide $\gamma(u)$ to $\gamma(u+s)$ and rotate both circles through $s$ radians. To check continuity across both limiting circles, write $v=|z|-2$ and $w=z/|z|$. The same formula on the closed annulus gives the whole motion:

$$F_s(v,w)=\left(\frac{v+\tanh s}{1+v\tanh s},\ e^{is}w\right).$$

The denominator is positive for $-1\leq v\leq1$. The new radial coordinate fixes both endpoints and equals $\tanh(u+s)$ when $v=\tanh u$. This proves joint continuity on $Y$ and gives inverse $F_{-s}$. Time one changes every spiral parameter and rotates each circle through one radian, so $F_1$ has no fixed point. But times zero to one give a homotopy from the identity to $F_1$. Its induced maps in degrees zero and one are identities, and hence $L(F_1)=3-2=1$. The failure is in extending the fixed-point implication to this compact space, not in forming or computing its trace.

See Frédéric Paulin, [*Topologie algébrique élémentaire*, E.85(3), p.178](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=178) and [the worked indication, p.193](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=193). The same example occurs immediately after Theorem 2C.3 in Allen Hatcher, [*Algebraic Topology*, §2.C, p.179](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=188).
