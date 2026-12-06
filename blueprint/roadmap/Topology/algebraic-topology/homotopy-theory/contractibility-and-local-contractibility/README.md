# Contractibility and local contractibility

- [Contractible space](contractible-space.md)
- [Nullhomotopic map](nullhomotopic-map.md)
- [Contractible open neighbourhoods in a CW complex](cw-contractible-open-neighbourhoods.md)

## A contractible comb that cannot contract while fixing its tip

In the Euclidean plane, take the base segment $[0,1]\times\{0\}$ and attach a vertical unit segment at each coordinate in $D=\{0\}\cup\{2^{-n}:n=0,1,2,\ldots\}$. Give the resulting closed comb $C$ the subspace topology, and mark the tip $p=(0,1)$ of the limiting segment.

The identity of $C$ is [nullhomotopic](nullhomotopic-map.md), even with the *final* constant prescribed to be $p$. First move $(x,y)$ to $(x,0)$ by multiplying its height by $1-t$. Next slide $(x,0)$ to $(0,0)$ along the base. These two stages contract the whole comb while fixing $(0,0)$. Finally move the common image up the limiting segment to $p$. This is a homotopy to the constant map at $p$, but it moves $p$ during the first stage.

No other contraction can keep $p$ fixed throughout. Suppose $H:C\times[0,1]\to C$ did so, starting at the identity and ending at $p$. Let $U$ consist of points of height greater than $1/2$. The open set $H^{-1}(U)$ contains $\{p\}\times[0,1]$. By compactness of the time interval it contains $V\times[0,1]$ for some neighbourhood $V$ of $p$ in $C$. Choose a tooth tip $(2^{-n},1)\in V$. Its track would be a path in $U$ to $p$. Above height $1/2$ the horizontal coordinate belongs to $D$; a continuous path there cannot cross from $2^{-n}$ to $0$, since its projection would have to take every intermediate real value. Thus $\{p\}$ is a retract of $C$, and its inclusion is a homotopy equivalence, but it is **not** a strong deformation retract. The obstruction concerns a contraction of the *whole* comb: it is the fixed tip and compact time interval that force a nearby tip's entire track to stay in $U$.

Source: Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=23), ENS 2009–10, §2.3, Exercise E.7, p.23 (posed). Compare Allen Hatcher, [*Algebraic Topology*, Chapter 0, Exercises 5–6(a), p.18](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=27), for the neighbourhood test and a different comb.
