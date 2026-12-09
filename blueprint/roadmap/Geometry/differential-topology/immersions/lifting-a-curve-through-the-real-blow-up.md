# Lifting an immersed curve through a real projective blow-up

The real projective blow-up of the origin records both a position $x$ and a line through the origin containing $x$. For $n\ge1$, write $[v]=\mathbb Rv$ when $v\ne0$, and give

$$
E_n=\{(x,L)\in\mathbb R^n\times\mathbb{RP}^{n-1}:x\in L\}
$$

the subspace topology. Write $b(x,L)=x$. Over a nonzero point $x$ there is just $(x,[x])$; over zero there is one point $(0,L)$ for each line $L$.

Let $I$ be a nondegenerate real interval and $\gamma:I\to\mathbb R^n$ a smooth curve with nowhere-zero velocity. Put $Z=\gamma^{-1}(0)$. Suppose that $\gamma$ is injective on $I\setminus Z$ and that for distinct $s,t\in Z$ the vectors $\gamma'(s)$ and $\gamma'(t)$ are not collinear. Then there is a unique continuous lift $\widetilde\gamma:I\to E_n$ with $b\circ\widetilde\gamma=\gamma$, and it is simple (injective). At a visit $s$ to zero it takes the value $(0,[\gamma'(s)])$: the line records the branch, not an orientation of it.

## Proof

Away from $Z$ the lift is forced to be $t\mapsto(\gamma(t),[\gamma(t)])$. This is continuous: wherever the $i$th component of a nonzero vector is nonzero, its line has coordinates given by the ratios of the other components to that component.

Fix $s\in Z$. For $t\in I$ different from $s$, take the **signed** secant vector

$$
q_s(t)=\frac{\gamma(t)-\gamma(s)}{t-s}.
$$

It tends to $\gamma'(s)$ by the definition of the derivative. Choose $i$ with $\gamma'_i(s)\ne0$. Then $q_{s,i}(t)\ne0$ for $t$ sufficiently close to $s$, so $\gamma(t)=(t-s)q_s(t)\ne0$ there for $t\ne s$. In particular $s$ is an isolated zero. On this punctured neighbourhood $[\gamma(t)]=[q_s(t)]$, even when $t-s<0$. The projective coordinates $q_{s,j}(t)/q_{s,i}(t)$ tend to $\gamma'_j(s)/\gamma'_i(s)$. Assigning the line $[\gamma'(s)]$ therefore makes the lift continuous at $s$. This vector limit does not require a common mean-value point for all components.

The isolated zeros have dense complement in the nondegenerate interval $I$. Two continuous lifts agree on that complement, so they agree everywhere since $E_n$ is Hausdorff. For simplicity, two visits to nonzero positions are distinguished by $\gamma$ by hypothesis. A zero and a nonzero position are distinguished by $b$. Two different visits to zero are distinguished by the second coordinate because their tangent lines are different.

For example, let $\gamma(t)=(t^2-1,t(t^2-1))$ on $\mathbb R$. Its velocity $(2t,3t^2-1)$ never vanishes. At a nonzero position the slope is the ratio of the second component to the first, namely $t$, so these positions distinguish their parameters. The positions at $t=-1$ and $t=1$ are both zero, but their velocity lines have slopes $-1$ and $1$. In the chart that records the first position coordinate and the slope, the lift is $t\mapsto(t^2-1,t)$, including those two visits.

## Depends on

- [Projective space as the antipodal quotient of the unit sphere](../../../Topology/continua-infinite-dimensional/topology-of-infinite-dimensional-banach-and-hilb/projective-hilbert-space.md)

## Proof depends on

- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*, ENS 2006–07, E.70(1–4), pp. 85–86](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=85). Part (4) on p. 86 states the continuous simple lift under the two separation hypotheses. The [indications, pp. 91–92](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=91), give the punctured inverse, the tangent line at a zero and uniqueness by density. The signed secant above justifies the projective limit directly. The polynomial curve illustrates the two hypotheses.
