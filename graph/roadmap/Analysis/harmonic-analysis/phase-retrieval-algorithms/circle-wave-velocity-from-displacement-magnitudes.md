# Circle wave velocity from displacement magnitudes

On the circle $\mathbb T_L=\mathbb R/L\mathbb Z$, $L>0$, solve $u_{tt}=c^2u_{xx}$ at known speed $c>0$, with zero initial displacement and real initial velocity $h\in L^2(\mathbb T_L)$ of mean zero. Observe **displacement magnitude** $|u(x,t)|$, not signed displacement, velocity magnitude, or wave energy. All spatial positions and times are labeled. Global negation of $h$ is undetectable.

The whole movie $|u(x,t)|$, $x\in\mathbb T_L$, $0\le t\le S$, determines every such $h$ up to a global sign **if and only if $S\ge L/(4c)$**. At this time even the two antipodal positions of a pair in the reconstruction below are covered. Every shorter horizon admits two smooth velocities unrelated by a global sign that give identical movies. Moreover **no finite preassigned list of full frames**, however late or irregular, suffices uniformly for all smooth real mean-zero velocities.

There is nevertheless an exact two-frame result. Fix $T>0$. If $2cT/L$ is irrational and $u(\cdot,T)$ is nonzero almost everywhere, the frames at $T,2T$ determine $h$ up to a global sign among *all* admissible velocities. Without the nonvanishing or irrationality hypotheses the sign-graph and Fourier tests below give an exact range test and describe all partners, including resonant invisible modes.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](../../partial-differential-equations/wave-equation-on-the-line/classical-solution-of-the-wave-equation-on-the-line.md): the Cauchy data here fix the initial value and its first time derivative. We use the finite-energy (periodic, weak) solution for $L^2$ velocity, not a $C^2$ requirement. Its displacement has a continuous representative, as follows from the primitive formula below. The mean-zero assumption rules out a uniform-in-space velocity and gives a periodic primitive.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md): choose a real absolutely continuous periodic $H$ with $H'=h$; integrating $h$ around the period gives zero. The line formula for the periodic lift, scaled to speed $c$ and zero displacement, is

$$2c\,u(x,t)=H(x+ct)-H(x-ct).$$

It holds for smooth data and extends to $L^2$ velocity: smooth periodic mean-zero approximations converge in $L^2$, their primitives with a common base value converge uniformly by Cauchy–Schwarz, and the translated velocity and strain converge in $L^2$ at every time. The formula is the energy solution; uniqueness follows, for example, by taking spatial Fourier coefficients in the wave equation and solving each scalar Cauchy problem.

The movie supplies $|H(y)-H(z)|$ for each pair at circular distance at most $2cS$ along a shortest arc: choose its midpoint as $x$ and half its length divided by $c$ as $t$. Conversely any pair occurring in a reading is separated by at most $2ct$ in circular distance. At the claimed horizon all unordered pairs occur since their shortest distance is at most $L/2$; either shortest midpoint works in the antipodal case. To reconstruct the scalar primitive from the labeled distances $d(y,z)$, choose two positions $y_0,y_1$ with measured difference $a=d(y_0,y_1)>0$. Translate and reflect its real values so that $H(y_0)=0$, $H(y_1)=a$. Then

$$H(z)=\frac{d(z,y_0)^2-d(z,y_1)^2+a^2}{2a}.$$

If no positive difference exists the primitive is constant and the velocity zero. Differentiating the reconstructed $H$ recovers $h$ in $L^2$ with exactly the allowed sign freedom.

For $2cS<L/2$, choose two small arcs about antipodes whose closures have mutual distance greater than $2cS$, with a nonconstant smooth real bump $F$ in one and $G$ in the other. The primitives $F+G$ and $F-G$ have smooth periodic derivatives not equal up to a single sign. An observed pair cannot meet both supports. Hence their primitive differences have identical magnitudes at every observed pair, proving sharpness. For finitely many prescribed times $t_i$, the only oriented separations sampled are $2ct_i\bmod L$ and their negatives. Choose two distinct centers with difference outside this finite set and its negatives, then disjoint small arcs about them whose difference sets still avoid every sampled separation. The same two-bump construction is invisible at every chosen time. No comparison of the largest sampled time with a period changes this finite-list obstruction.
- [Fourier series of a square-integrable function converge in L²](../fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): for the two-frame test let $a=cT$, $v(x)=u(x,T)$, and denote the measured magnitudes at $T,2T$ by $p(x),q(x)$. First require real continuous nonnegative periodic $p,q$. Telescoping the primitive over two adjacent intervals gives $u(x+a,2T)=v(x)+v(x+2a)$. Thus the real products at shift $2a$ are measured without knowing their individual signs:

$$D(x)=\tfrac12\big(q(x+a)^2-p(x)^2-p(x+2a)^2\big)=v(x)v(x+2a).$$

Require $|D(x)|=p(x)p(x+2a)$ everywhere. In particular $D$ must be zero when either factor vanishes. Make the connected components of the open set $\{p>0\}$ the vertices of a graph. Whenever $x$ and $x+2a$ are in that open set, put an edge between their components with label $\operatorname{sign}D(x)$. Retain all constraints, including loops and possible parallel edges. A continuous signed first frame must be $v=\sigma_C p$ on each component $C$, zero elsewhere, with $\sigma_C\in\{-1,1\}$. The labels prescribe $\sigma_C\sigma_{C'}$ on every edge. These equations have solutions exactly when every finite closed walk has label product $+1$: choose a root sign on each graph-connected component and propagate along finite paths. Different choices are precisely independent reversals on those graph-connected components. The resulting functions are continuous even where components accumulate, since $p$ vanishes there. When $p=0$ identically the graph is empty and the sole candidate signed frame is zero. For every candidate, the product identity and nonnegativity of $q$ ensure $|v(x)+v(x+2a)|=q(x+a)$.

There is one further test: not every signed periodic function is a displacement obtainable from a mean-zero $L^2$ initial velocity. Put $\xi_k=2\pi k/L$ and let $v_k$ be the Fourier coefficients for normalized length. The primitive formula gives $v_0=0$ and $v_k=h_k\sin(\xi_k a)/(c\xi_k)$ for $k\ne0$. Require $v_0=0$, $v_k=0$ at every nonzero index with $\sin(\xi_k a)=0$, and

$$\sum_{k\ne0:\,\sin(\xi_k a)\ne0}\left|\frac{c\xi_k v_k}{\sin(\xi_k a)}\right|^2<\infty.$$

Keep exactly those sign assignments passing these tests. On the nonresonant indices set $h_k$ equal to the tested quotient; on the resonant nonzero indices choose any square-summable conjugate-symmetric coefficients, and put $h_0=0$. Fourier completeness and Parseval give real $L^2$ velocities. Their continuous displacements agree with $v$ at $T$ since all coefficients agree, and the telescoping identity then verifies the second frame. Conversely every compatible velocity has been included, proving the range and partner classification. The divisibility condition here is weighted square summability, not just absence of exact resonances.

For the irrational case, let $v,\tilde v$ be two compatible signed frames and suppose $p>0$ almost everywhere. The ratio $r=\tilde v/v$ there takes just the values $\pm1$. Matching products force $r(x+2a)=r(x)$ almost everywhere, since the union of the two translated zero sets is null. For $k\ne0$, the rotation multiplies the $k$-th Fourier coefficient by $e^{i\xi_k 2a}\ne1$, hence that coefficient of $r$ vanishes. Fourier completeness gives a single constant sign. Irrationality also makes every nonzero velocity index nonresonant; the Fourier inversion transfers the same sign to $h$. This conclusion and the finite-schedule counterexamples concern different classes: the latter do not require a first frame nonzero almost everywhere.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=57), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3.3, (2.3.8)–(2.3.14), printed p. 47, for the line Cauchy problem and its d’Alembert formula; §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for complex Fourier coefficients and orthogonality. The sharp unsigned observation horizon, finite-schedule obstruction, sign-graph and range tests, and two-frame uniqueness criterion are deductions here.
