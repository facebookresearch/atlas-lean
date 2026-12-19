
# Multiplicatively separable payoffs give block segregation

In the [marriage model with search frictions](search-equilibrium-in-the-ntu-marriage-model.md), suppose that $f(x, y) = \gamma_1(x)\, \gamma_2(y)$ with $\gamma_1 > 0$ and $\gamma_2$ strictly increasing, so that Assumption 1 holds. Then in every search equilibrium there are finitely many numbers $1 > \theta_1 > \theta_2 > \cdots > \theta_k = 0$ such that, with the classes

$$C_1 = [\theta_1, 1], \qquad C_j = [\theta_j, \theta_{j-1}) \quad (2 \le j \le k),$$

every type $x \in C_j$ has matching set $M(x) = C_j$. In particular $y \in M(x)$ if and only if $x$ and $y$ lie in the same class.

## Depends on

- [Search equilibrium in the marriage model with nontransferable utility](search-equilibrium-in-the-ntu-marriage-model.md)

## Proof depends on

- [Acceptance sets are upper intervals with an indifferent threshold partner](acceptance-sets-are-upper-intervals.md): $A(x) = [a(x), 1]$, with $f(x, a(x)) = V(x)$ if $a(x) > 0$ and $f(x, 0) \ge V(x)$ if $a(x) = 0$, and $M(x) = \{ y : y \ge a(x),\ x \ge a(y) \}$.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): for the existence of a threshold on each block.

*Preliminaries.* $\gamma_2(y) = f(x_0, y)/\gamma_1(x_0)$ for any fixed $x_0$, so $\gamma_2$ is continuous and positive, as $f$ is. The unmatched density is positive, $u = \delta l / (\delta + \rho \int_{M(x)} u) > 0$, and $u \le l \le \bar l$. For a Borel set $S$ put

$$\Phi(S) = \frac{\int_S \gamma_2(y)\, u(y)\, dy}{\kappa + \int_S u(y)\, dy}.$$

Dividing the (values) formula by $\gamma_1(x)$ gives $c(x) := V(x)/\gamma_1(x) = \Phi(M(x))$. Then $A(x) = \{ y : \gamma_2(y) \ge c(x) \}$, so the threshold $a(x)$ depends on $x$ only through $c(x)$: $a(x) = 0$ if $\gamma_2(0) \ge c(x)$, and otherwise $a(x)$ is the point with $\gamma_2(a(x)) = c(x)$.

*Blocks.* For $\tau \in (0, 1]$ let $D_\tau = [0, \tau)$ when $\tau < 1$, and $D_1 = [0, 1]$. For $t \in [0, \tau]$ put $h_\tau(t) = \Phi([t, \tau))$; the endpoint $1$ does not change the integrals.

*Lemma (one block).* Fix $\tau \in (0, 1]$.

1. There is exactly one $t_\tau \in [0, \tau)$ with $t_\tau = 0$ and $\gamma_2(0) \ge h_\tau(0)$, or with $t_\tau > 0$ and $\gamma_2(t_\tau) = h_\tau(t_\tau)$. Write $h^* = h_\tau(t_\tau)$.
2. $\Phi(S) \le h^*$ for every Borel $S \subseteq D_\tau$.
3. Suppose that $M(x) \subseteq D_\tau$ for every $x \in D_\tau$. Then every $x \in D_\tau$ has $a(x) \le t_\tau$; every $x \in [t_\tau, \tau)$, and $x = 1$ when $\tau = 1$, has $a(x) = t_\tau$ and $M(x) = D_\tau \cap [t_\tau, 1]$; and every $x \in [0, t_\tau)$ has $M(x) \subseteq [0, t_\tau)$.

*Proof of part 1.* Existence: $g(t) = \gamma_2(t) - h_\tau(t)$ is continuous on $[0, \tau]$, and $g(\tau) = \gamma_2(\tau) > 0$. If $g(0) \ge 0$, take $t_\tau = 0$. Otherwise the intermediate value theorem gives $t \in (0, \tau)$ with $g(t) = 0$.

Uniqueness: let $t_1 < t_2$ in $[0, \tau)$ with $t_2$ a solution, so $\gamma_2(t_2) = h_\tau(t_2)$ (here $t_2 > 0$). Put $m = \int_{t_1}^{t_2} u > 0$ and $n = \int_{t_1}^{t_2} \gamma_2 u$. Then $\gamma_2(t_1) < n/m < \gamma_2(t_2)$, because $\gamma_2$ is strictly increasing and $u > 0$. Now $h_\tau(t_1)$ is the mediant

$$h_\tau(t_1) = \frac{n + \int_{t_2}^\tau \gamma_2 u}{m + \kappa + \int_{t_2}^\tau u}$$

of $n/m$ and $h_\tau(t_2) = \gamma_2(t_2)$, so it lies strictly above $\min\{n/m, \gamma_2(t_2)\} > \gamma_2(t_1)$. Thus $g(t_1) < 0$, and $t_1$ is not a solution of either kind.

*Proof of part 2.* $\gamma_2 - h^* \ge 0$ on $[t_\tau, 1]$ and $\gamma_2 - h^* < 0$ on $[0, t_\tau)$; when $t_\tau = 0$ the first holds everywhere, because $\gamma_2 \ge \gamma_2(0) \ge h^*$. The definition of $h^*$ gives $\int_{[t_\tau, \tau)} (\gamma_2 - h^*) u = \kappa h^*$. So for $S \subseteq D_\tau$,

$$\int_S (\gamma_2 - h^*)\, u \le \int_{[t_\tau, \tau)} (\gamma_2 - h^*)\, u = \kappa h^*,$$

which rearranges to $\Phi(S) \le h^*$.

*Proof of part 3.* For $x \in D_\tau$, part 2 gives $c(x) = \Phi(M(x)) \le h^*$. If $t_\tau > 0$, then $\gamma_2(t_\tau) = h^* \ge c(x)$, so $a(x) \le t_\tau$; if $t_\tau = 0$, then $\gamma_2(0) \ge h^* \ge c(x)$, so $a(x) = 0$.

Now let $x \ge t_\tau$ be in $D_\tau$. Every $y \in D_\tau$ has $a(y) \le t_\tau \le x$, so $D_\tau \subseteq \Omega(x)$. With $M(x) \subseteq D_\tau$ this gives $M(x) = A(x) \cap D_\tau = D_\tau \cap [a(x), 1]$, and then $c(x) = h_\tau(a(x))$. Since $a(x) \le t_\tau < \tau$, the threshold conditions make $a(x)$ a solution of the kind in part 1, so $a(x) = t_\tau$.

Finally let $x < t_\tau$. A type $y \in D_\tau$ with $y \ge t_\tau$ has $A(y) = [t_\tau, 1] \not\ni x$, so $y \notin \Omega(x)$. Hence $M(x) \subseteq D_\tau \cap [0, t_\tau) = [0, t_\tau)$.

*The classes.* Put $\tau_0 = 1$; the hypothesis of part 3 holds for $\tau_0$ trivially. While $\tau_{j-1} > 0$, put $\tau_j = t_{\tau_{j-1}} < \tau_{j-1}$. Part 3 makes the class $D_{\tau_{j-1}} \cap [\tau_j, 1]$ the matching set of each of its members, and the hypothesis of part 3 holds for $\tau_j$.

The recursion stops: if every $\tau_j$ were positive, then $\tau_j$ would decrease to a limit, so $\int_{\tau_{j+1}}^{\tau_j} u \le \bar l (\tau_j - \tau_{j+1}) \to 0$. But the threshold equation gives

$$\gamma_2(0) < \gamma_2(\tau_{j+1}) = h_{\tau_j}(\tau_{j+1}) \le \frac{\gamma_2(1)}{\kappa} \int_{\tau_{j+1}}^{\tau_j} u,$$

whose right side tends to $0$, which contradicts $\gamma_2(0) > 0$. So some $\tau_k = 0$, and $\theta_j = \tau_j$ gives the classes, with $\theta_1 = t_1 < 1$.

## Sources
- L. Smith, "The marriage model with search frictions", *Journal of Political Economy* 114(6):1124–1144, 2006, <https://doi.org/10.1086/510440> (version read: the author's copy with the journal pagination, <https://users.ssc.wisc.edu/~lones/wp-content/uploads/2016/12/marriage-JPE.pdf>): Section VB, Lemma 7 (with its proof in Appendix A) and Proposition 2 (the folk NTU matching result) with its proof. The source states the result for identical von Neumann–Morgenstern preferences, which its Lemma 7 shows to be multiplicative separability; this page assumes the separable form directly and does not state Lemma 7. The source's proof says that members of the top class accept the same set because they face the same opportunities; this page proves that through the uniqueness of the threshold on each block, and proves the finiteness of the recursion from $\gamma_2(0) > 0$. The source's claim that there are infinitely many classes exactly when $\gamma_2(0) = 0$ concerns payoffs that vanish at the bottom type, which the model's standing assumption $f > 0$ excludes, and is not stated here.
