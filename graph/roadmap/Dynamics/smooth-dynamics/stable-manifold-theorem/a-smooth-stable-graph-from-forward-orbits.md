# A smooth stable graph from forward orbits alone

Let $E_s,E_u$ be real Banach spaces, with the maximum norm on $E=E_s\times E_u$. Write $T(s,u)=(Ss,Uu)$, with $S$ bounded linear and $U$ bounded linear with bounded inverse. Fix $0<\kappa\le1$. Suppose $F=T+f$, where $f(0)=0$, $f$ is globally $\delta$-Lipschitz, and

$$q=\max\{(\|S\|+\delta)/\kappa,\ \|U^{-1}\|(\kappa+\delta)\}<1.$$

For each $a\in E_s$ there is exactly one $u=G(a)$ for which $\sup_{n\ge0}\kappa^{-n}\|F^n(a,u)\|$ is finite. In fact the weighted norms tend to zero. The map $G$ fixes zero and is $q$-Lipschitz. The restriction of $F$ to this forward-invariant graph is $(\|S\|+\delta)$-Lipschitz. If $\kappa<1$ and $f$ is $C^k$ for a positive integer $k$, the same graph map is $C^k$; if also $Df(0)=0$, then $DG(0)=0$. No inverse of $S$ or $F$ is needed, and the spaces need not be finite dimensional.

## Solving for the initial unstable coordinate

Prescribe $s_0=a$. The unknowns are $(s_n)_{n\ge1}$ and $(u_n)_{n\ge0}$; give each sequence the supremum norm with weight $\kappa^{-n}$. These spaces are complete by coordinate rescaling to bounded sequences. From a trial pair form a new pair by

$$s'_{n+1}=Ss_n+f_s(s_n,u_n),\qquad u'_n=U^{-1}\big(u_{n+1}-f_u(s_n,u_n)\big),\quad n\ge0.$$

The two weighted estimates on differences are exactly the two numbers in the maximum defining $q$, **including** a change in $a$ in the input maximum. The zero sequence solves the problem for $a=0$. At each $a$ the contraction has a unique fixed sequence; its equations in chronological order say precisely that this is an orbit of $F$. If $d$ is the norm of the difference between the two fixed sequences for $a,b$, then $d\le q\max\{\|a-b\|,d\}$, hence $d\le q\|a-b\|$. Evaluation at $u_0$ gives $G$. Shifting the orbit proves forward invariance. The distance between two graph points equals the distance between their stable coordinates, also after one iterate. Iterating the stable-coordinate estimate gives the claimed weighted limit, since $(\|S\|+\delta)/\kappa<1$.

## Why the weight matters for differentiability

For $\kappa<1$, every sequence of finite weighted norm tends to zero in $E$. The closure of its set of coordinates is compact, even in an infinite-dimensional Banach space. For the substitution $x\mapsto(f(x_n))_n$ the candidate derivative of order $j$ at $x$ is coordinatewise $D^j f(x_n)$. It is bounded as a multilinear map into the weighted space: after division by $\kappa^n$ the product of $j$ input increments retains the factor $\kappa^{(j-1)n}\le1$. The derivatives of $f$ are bounded near the compact set of coordinates, and a finite neighbourhood cover gives uniform continuity **at that set** against sufficiently small perturbations. The integral remainder in Taylor's formula therefore tends to zero in the weighted norm at the required order. This proves $C^k$ substitution without imposing uniform derivative bounds on all bounded subsets of $E$. The same statement for all bounded sequences does not follow by dropping the weight argument.

The two update rules thus give a $C^k$ map $\Theta(a,z)$. In $z-\Theta(a,z)=0$, the derivative in $z$ is invertible by the geometric series because $\|D_z\Theta\|\le q$. The Banach-space implicit function theorem gives $C^k$ dependence; its local solutions agree with the unique fixed sequence. Alternatively, the Lipschitz estimate on the solution and the differentiability remainder of $\Theta$ give the derivative $(I-D_z\Theta)^{-1}D_a\Theta$ directly; differentiating it recovers successive orders. If $Df(0)=0$, the linearised unstable recurrence is $u_n=U^{-1}u_{n+1}$ and $\kappa\|U^{-1}\|<1$ forces $u_0=0$ in the weighted space. This proves tangency; one cannot infer it just from a Lipschitz constant below one.

For example $F(s,u)=(0,2u+\eta(1-\cos s))$ on $\mathbb R^2$ with $0<\eta<1/4$ satisfies the hypotheses at $\kappa=1/2$. The stable graph is $u=-\eta(1-\cos s)/2$: its entire image goes to zero in one step. Thus forward invariance need not be equality. In particular, reversing time here would not construct an unstable leaf of a diffeomorphism.

## Depends on

- [Normed vector spaces](../../../Analysis/banach-spaces/normed-spaces/normed-space.md), with completeness on both summands.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md), applied on the whole Banach space.

## Proof depends on

- [Existence of a fixed point when the iterated Lipschitz bounds tend to zero](../../../Analysis/fixed-point-theory/exists-fixed-point-of-iterate-lipschitz.md), with bounds $q^n$; the strict contraction inequality gives uniqueness.
- [The fixed point of a contracting map](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point.md)

## Expansion

Distinguish selecting the forward orbit in a weighted space, obtaining the decay and graph estimate from its time shift, and differentiating the sequence substitution. For $\kappa=1$ the orbit test means boundedness; it does not ask for a bounded backward prehistory. Under the strict bounds one may choose a slightly smaller weight still greater than $\|S\|+\delta$: the contraction along the old graph identifies both graphs. This also recovers smoothness at weight one when $f$ is $C^k$, without differentiating substitution on the whole unweighted bounded-sequence space.

- Define, for a real Banach space $B$ and $0<\kappa\le1$, the weighted sequence space of sequences $(x_n)$ in $B$ with $\sup_n\kappa^{-n}\|x_n\|<\infty$, normed by this supremum (Paulin, 2022–23, proof of Théorème 5.25).
- Prove that each weighted sequence space is a Banach space (used without proof in Paulin, 2022–23, proof of Théorème 5.25).
- Prove that if $X$ and $Z$ are metric spaces, $Z$ is complete and nonempty, and $\Theta\colon X\times Z\to Z$ is $\delta'$-Lipschitz for the maximum metric with $\delta'<1$, then each map $\Theta(x,\cdot)$ has exactly one [fixed point](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point.md) $\varphi(x)$ and $\varphi$ is $\delta'$-Lipschitz (Paulin, 2022–23, Théorème 5.26).
- Prove that if moreover $Z$ is a Banach space, $X$ is open in a Banach space and $\Theta$ is of class $C^k$, then $\varphi$ is of class $C^k$ with $d_x\varphi=(\mathrm{id}-d_2\Theta)^{-1}\circ d_1\Theta$ at $(x,\varphi(x))$ (stated without proof in Paulin, 2022–23, Théorème 5.26).
- Define, writing $f=(f_s,f_u)$, the map $\Theta(a,(x_s^n)_{n\ge1},(x_u^n)_{n\ge0})=((y_s^n)_{n\ge1},(y_u^n)_{n\ge0})$ on $E_s$ times the product of the weighted spaces of $E_s$-sequences and $E_u$-sequences by $y_s^{n+1}=Sx_s^n+f_s(x_s^n,x_u^n)$ and $y_u^n=U^{-1}\big(x_u^{n+1}-f_u(x_s^n,x_u^n)\big)$ for $n\ge0$, where $x_s^0=a$ (Paulin, 2022–23, proof of Théorème 5.25).
- Prove that $\Theta$ is $q$-Lipschitz for the maximum norm (Paulin, 2022–23, proof of Théorème 5.25).
- Prove that $((x_s^n)_{n\ge1},(x_u^n)_{n\ge0})$ is a fixed point of $\Theta(a,\cdot)$ if and only if $F(x_s^n,x_u^n)=(x_s^{n+1},x_u^{n+1})$ for every $n\ge0$, where $x_s^0=a$ (Paulin, 2022–23, proof of Théorème 5.25).
- Prove that $\|F_s(x)-F_s(y)\|\le(\|S\|+\delta)\|x-y\|$ for all $x,y\in E$, where $F_s$ is the $E_s$-component of $F$ (Paulin, 2022–23, proof of Théorème 5.25).
- Prove that any two points $(a,G(a))$ and $(b,G(b))$ of the graph of $G$ are at distance $\|a-b\|$ (Paulin, 2022–23, proof of Théorème 5.25).
- Prove that for $\kappa<1$ and $f$ of class $C^k$, the map $(x_n)_n\mapsto(f(x_n))_n$ of the weighted space of $E$-sequences to itself is of class $C^k$ (Paulin, 2022–23, proof of Lemme 5.27).
- Prove that for $\kappa<1$ and $f$ of class $C^k$, the map $\Theta$ is of class $C^k$ (Paulin, 2022–23, Lemme 5.27).
- Prove that the $u$-coordinate at time $0$ of $\Theta(a,0)$ is $-U^{-1}f_u(a,0)$ (Paulin, 2022–23, proof of Théorème 5.25).

## Sources

- Frédéric Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*, 2022–23, §5.8.1, Théorèmes 5.24–5.26 and Lemme 5.27, pp.139–143](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf#page=139), especially (54)–(58). The bound displayed here uses the two block norms separately as in the proof on p.141; it does not require dividing by the hyperbolicity constant of a zero block.
- For the implicit-function step: the [Banach-space $C^k$ implicit function and its derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitContDiff.lean#L54-L98). The finite-dimensional graph-transform and the smoothness of a manifold of full two-sided orbits are different assertions.
- F. Paulin, *Introduction aux systèmes dynamiques topologiques et différentiables*, M2 notes, 2022–23, PDF dated 3 December 2022 (sha256 f646f4e95474b48c5384da3a60fbfeae449bad2a48b79a861f56ec8ea9e821a3), pp. 139–143.
