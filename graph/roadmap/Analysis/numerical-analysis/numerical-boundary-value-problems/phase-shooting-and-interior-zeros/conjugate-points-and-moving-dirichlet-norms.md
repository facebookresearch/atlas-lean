# Conjugate points and moving Dirichlet norms

Let $q\in C^1(\mathbb R;\mathbb R)$. For every starting point $x$, let $s(t,x)$ solve the same equation at the same energy,

$$s_{tt}(t,x)+q(t)s(t,x)=0,\qquad s(x,x)=0,\qquad s_t(x,x)=1.$$

Assume $s(\cdot,x)$ has a zero strictly to the right of every start $x$, and denote its **first** such zero by $F(x)$. In the fixed spatial coordinate observe the two labeled functions

$$F(x),\qquad M(x)=\int_x^{F(x)}s(t,x)^2\,dt.$$

These records determine $q$ on the whole line. The terminal slope does not give an independent record: $F'(x)>0$ and $s_t(F(x),x)=-1/\sqrt{F'(x)}$. The next-zero map and this terminal slope alone do **not** determine $q$, even among smooth periodic potentials.

Here is a reconstruction for exact data known to arise from such a $q$. Both records are $C^3$, $M>0$, and they satisfy

$$M^{(3)}+4qM'+2q'M=2\big((F')^2-1\big).$$

Choose any $x_0$ and compute

$$J(x)=\int_{x_0}^{x}M(t)\big(F'(t)^2-1\big)\,dt,\qquad z(x)=\int_{x_0}^{x}\frac{dt}{M(t)}.$$

Let $T=z(F(x_0))>0$ and let $X$ be the inverse of $z$ on $[0,T]$ (that is, $X:[0,T]\to[x_0,F(x_0)]$). Find the **lowest Dirichlet eigenvalue** $C$ of the known operator $-d^2/dz^2-J(X(z))$ on $[0,T]$. Then, at every $x\in\mathbb R$,

$$q(x)=\frac{C+J(x)-\tfrac12 M(x)M''(x)+\tfrac14 M'(x)^2}{M(x)^2}.$$

Only one regular Dirichlet problem on one measured gap is needed. No high-energy limit, unknown spectral scale or boundary behavior at infinity enters this formula. It asserts recovery on the range of the data map, not that arbitrary positive $M$ and increasing $F$ are admissible.

## Depends on

- [Left-normalized Prüfer shooting phase](left-normalized-shooting-phase.md): the shot starts with the same Dirichlet normalization at each moving left endpoint. The value zero and slope one fix its amplitude as well as its phase. The integral $M$ is its squared $L^2$ norm on that first nodal interval, not the norm of an independently rescaled eigenfunction.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): solve the real first-order system for $(u,u')$ using two initial vectors $(1,0)$ and $(0,1)$ at a common point; denote the resulting scalar solutions by $u,v$. They are $C^3$ since $q\in C^1$ and $u''=-qu$, $v''=-qv$. Their Wronskian is $u v'-u'v=1$ everywhere: its derivative vanishes and its initial value is one. Thus

$$s(t,x)=u(x)v(t)-v(x)u(t).$$

Indeed the right side has the prescribed data and solves the equation in $t$. This determinant is also a solution of the equation in the *starting variable* $x$ with $t$ fixed. It supplies the joint $C^3$ dependence needed below. In particular $s_x(x,x)=-1$; this is the partial derivative in the second slot, not the total derivative of $s(x,x)$.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/implicit-function-theorem.md): the shot is positive immediately to the right of $x$. By the definition of $F$ it stays positive on $(x,F(x))$, and its first zero has negative derivative in $t$ (a zero of value and derivative would force the entire shot to vanish). The equation $s(t,x)=0$ therefore gives a local $C^3$ graph at $t=F(x)$. This graph continues to be the first zero for nearby starts: near the diagonal $s_t$ is positive, and near the terminal zero it is negative, uniformly after restricting to small neighborhoods. Between these neighborhoods the reference shot has a positive minimum on a compact subinterval, which persists for nearby starts. These local graphs show that $F$ is $C^3$ everywhere, whence $M$ is $C^3$ by integration with smooth endpoints and is strictly positive.
- [Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): for fixed $x$, both $s$ and $s_x$ solve the same equation in $t$ by the determinant formula. Their $t$-Wronskian $s s_{tx}-s_t s_x$ equals one, as can be seen at $t=x$. At $t=F(x)$ this gives $s_x(F(x),x)=-1/s_t(F(x),x)$. Implicit differentiation yields $F'=-s_x/s_t=1/s_t^2$ there, proving the terminal-slope formula with the negative sign.

For the moving norm put $G(t,x)=s(t,x)^2$. Since $s_{xx}=-q(x)s$, direct differentiation gives $G_{xxx}=-4q(x)G_x-2q'(x)G$. Both $G$ and $G_x$ vanish at each endpoint. Consequently $M'=\int_x^{F(x)}G_x\,dt$ and $M''=\int_x^{F(x)}G_{xx}\,dt$. In differentiating once more one must keep the endpoint contributions. At a zero of $s$, $G_{xx}=2s_x^2$; the upper term is $2s_x(F(x),x)^2F'(x)=2F'(x)^2$ and the lower is $2s_x(x,x)^2=2$. Integrating the fixed-$t$ identity for $G_{xxx}$ proves exactly the stated third-order equation. Multiplying by $M/2$ gives the total derivative

$$\left(qM^2+\tfrac12MM''-\tfrac14(M')^2\right)'=M\big((F')^2-1\big).$$

Integration leaves a single constant $C$ independent of $x$, giving the reconstruction formula except for its calibration.
- [The eigenfunction of index $n$ has $n$ interior zeros](zeros-of-the-eigenfunction-with-index-n.md): to identify that constant, use the genuine shot $y(t)=s(t,x_0)$ on its first zero interval and write $y(t)=\sqrt{M(t)}\,w(z(t))$. Because $z'=1/M$, the mixed first-derivative terms cancel and $y''=(\sqrt M)'' w+M^{-3/2} w_{zz}$. Multiplying $y''+qy=0$ by $M^{3/2}$ gives

$$w_{zz}+\big(qM^2+\tfrac12 MM''-\tfrac14(M')^2\big)w=0.$$

The coefficient in parentheses is $C+J(t)$, and $w$ vanishes at both transformed endpoints but is strictly positive between them. The transformed interval is compact, with real continuous potential and separated Dirichlet conditions. Its zero-free eigenfunction corresponds to the lowest eigenvalue by the interior zero count (Dirichlet angles $0,\pi$). Thus $C$ is exactly the computable eigenvalue in the statement, not an unknown parameter to be fitted across many intervals. In particular the procedure works on the line even if $z(\mathbb R)$ is not the whole line. If $F(x)=x+L$ for every $x$, then $J=0$ and $C=(\pi/T)^2$ by solving the free Dirichlet equation on the transformed gap. A different $x_0$ simply gives the calibration for its own primitive, reproducing the same $q$.

To see what is lost without $M$, let $\theta$ be smooth with $p=\theta'>0$ and set

$$q_\theta=p^2+\frac{p''}{2p}-\frac34\left(\frac{p'}p\right)^2,\qquad y(t,x)=\frac{\sin(\theta(t)-\theta(x))}{\sqrt{p(t)p(x)}}.$$

Differentiating $p^{-1/2}\sin(\theta(t)-\theta(x))$ twice cancels the cosine terms, since $2(p^{-1/2})'p+p^{-1/2}p'=0$. The remaining terms are $-q_\theta$ times the function. Direct substitution at $t=x$ gives the required value and slope, so this is the normalized shot. Take $\theta(t)=t+d\sin(4t)$ for $|d|<1/4$. Its phase is strictly increasing and increases by $\pi$ from $x$ to $x+\pi$, so $F(x)=x+\pi$ and every terminal slope is $-1$ for all these smooth periodic potentials. Nevertheless $q_\theta(0)=(1+4d)^2-32d/(1+4d)$ has derivative $-24$ in $d$ at zero. Hence an interval of small parameters gives pairwise different potentials; for small nonzero $d$ the values at $0$ and $\pi/4$ also differ, since the latter expression replaces $d$ by $-d$. The two records together distinguish potentials that even the full next-zero map with terminal slopes cannot separate.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), §9.1, (9.5)–(9.6) and Theorem 9.1, printed p. 218, for the Wronskian of two solutions and existence and uniqueness for specified initial data. Deriving the Liouville change of independent variable and amplitude is posed as an exercise in Problem 9.4, printed pp. 222–223; the change used here has $p=1$ and weight $r=M^{-2}$ in that normal form. The moving-norm identity, determination of its constant, inverse formula and counterexamples are deductions here.
