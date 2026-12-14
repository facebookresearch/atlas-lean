# Assignment economy with large firms

Worker types $x$ and firm types $y$ in
$[0, \infty)$ are distributed according to finite Borel measures $H_w$ and $H_f$. Each firm owns
one unit of a resource, such as a manager's time, which it can spread over worker types. Output
is given by a function $F(x, y, l, r)$: a firm of type $y$ that puts resources $r$ on $l$ workers
of type $x$ produces $F(x, y, l, r)$. The function $F$ is twice continuously differentiable on
$(0, \infty)^4$, satisfies $F(x, y, c l, c r) = c\, F(x, y, l, r)$ for $c > 0$ on $[0, \infty)^4$
and $F_{33} < 0$ on $(0, \infty)^4$, and is positive on $(0, \infty)^4$. It is strictly increasing
and strictly concave in $l$ on $(0, \infty)$ when $x, y, r > 0$, and in $r$ when $x, y, l > 0$.
Also $F(x, y, l, 0) = 0$, and for $x, y, r > 0$, $F_3 \to \infty$ as $l \to 0^+$ and $F_3 \to 0$
as $l \to \infty$. Subscripts are partial derivatives in the order $(x, y, l, r)$, and only the
values of $F$ on $[0, \infty)^4$ enter. The economy comes with:

* the output per unit of resource at intensity $\theta$, $f(x, y, \theta) = F(x, y, \theta, 1)$,
  with $F(x, y, l, r) = r\, f(x, y, l / r)$ for $r > 0$;
* the firm's problem: given a wage schedule $w \colon [0, \infty) \to [0, \infty)$, a pair
  $(x, \theta)$ solves the problem of a firm of type $y$ when it maximizes
  $f(x', y, \theta') - \theta'\, w(x')$ over $x', \theta' \ge 0$;
* feasible allocations: a resource allocation is a Borel measure $\mathcal R$ on $[0, \infty)^3$,
  $\mathcal R(A \times B \times \Theta)$ being the resources that firms with types in $B$ put on
  workers with types in $A$ at intensities in $\Theta$; it is feasible when its marginal on firm
  types is at most $H_f$ and $\int_{A \times [0, \infty)^2} \theta\, d\mathcal R \le H_w(A)$ for
  every Borel set $A$ of worker types;
* equilibria: pairs $(w, \mathcal R)$ of a wage schedule and a feasible allocation such that every
  point $(x, y, \theta)$ of the support of $\mathcal R$ solves the problem of a firm of type $y$,
  and $\int_{I \times [0, \infty)^2} \theta\, d\mathcal R = H_w(I)$ on every interval $I$ of
  worker types with $w > 0$ at each of its points;
* the type allocation, the image of $\mathcal R$ under $(x, y, \theta) \mapsto (x, y)$;
* positive (negative) assortative matching: there is an $H_f$-null set $N$ of firm types such that
  any two points $(x, y)$ and $(x', y')$ of the support of the type allocation with
  $y, y' \notin N$ satisfy $(x' - x)(y' - y) \ge 0$ (respectively $\le 0$);
* differentially assortative matching: the support of $\mathcal R$ lies on a curve
  $\{(x, \mu(x), \theta(x))\}$ for functions $\mu$ and $\theta$ that are differentiable on
  $[0, \infty)$, with $\theta > 0$ and $\mu$ strictly monotone there.

## Sources

- introduced here, for the assignment economy of J. Eeckhout and P. Kircher, *Assortative matching with large firms*, Econometrica 86 (2018), pp. 88–92 (the agents, the output function with constant returns and its assumptions, with the Inada conditions for $x, y, r > 0$ in footnote 3 on p. 89, $f$ (2), the firm's problem (3), feasibility (4), Definition 1 and the definitions of assortative matching), which is stated there with $F \colon [0, \infty)^4 \to (0, \infty)$ twice differentiable and strictly concave in each quantity in the interior, the type distributions and each firm's allocation described by distribution functions, optimality required of each firm's whole allocation through (3) (the problem per unit of resource is (6) in Lemma 1, p. 93), feasibility imposed on intervals of worker types, market clearing on intervals where wages are positive almost everywhere, and assortative matching defined through the supports of the firms' labor demands. Pages 88–92 state neither the condition $F_{33} < 0$ nor differentially assortative matching as defined here; the simpler notion on p. 92 asks that almost every active firm type $y$ hire a single worker type $\nu(y)$, with $\nu$ strictly monotone.
