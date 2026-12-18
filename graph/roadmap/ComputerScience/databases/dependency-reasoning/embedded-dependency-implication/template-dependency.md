# Template and equality-generating dependencies

Fix a finite set $U$ of attributes, the universe. Each attribute $A \in U$ has an infinite domain $\mathrm{DOM}(A)$, and
$\mathrm{DOM}(U)$ is the union of these domains. The universe is *untyped* when all attributes have the same domain and
*typed* when distinct attributes have disjoint domains. A tuple is a map $w$ on $U$ with $w(A) \in \mathrm{DOM}(A)$ for
each $A \in U$; for $X \subseteq U$, $w[X]$ is its restriction to $X$. A relation is a nonempty set of tuples, finite or
infinite, and $\mathrm{VAL}(I)$ is the set of values that occur in the tuples of $I$. A valuation is a partial map
$\alpha : \mathrm{DOM}(U) \to \mathrm{DOM}(U)$ that sends every value of $\mathrm{DOM}(A)$ at which it is defined into
$\mathrm{DOM}(A)$, for each $A \in U$; it acts on tuples coordinatewise, and it is a valuation on $I$ when it is defined
exactly on $\mathrm{VAL}(I)$.

- A *template dependency* (td) is a pair $\langle w, I \rangle$ of a tuple $w$ and a finite relation $I$. A relation
  $J$ satisfies it when every valuation $\alpha$ on $I$ with $\alpha(I) \subseteq J$ extends to a valuation $\alpha'$
  on $I \cup \{w\}$, agreeing with $\alpha$ on $\mathrm{VAL}(I)$, with $\alpha'(w) \in J$. It is *total* when
  $\mathrm{VAL}(w) \subseteq \mathrm{VAL}(I)$.
- An *equality-generating dependency* (egd) is a pair $\langle a = b, I \rangle$ of a finite relation $I$ and values
  $a, b \in \mathrm{VAL}(I)$, which in the typed case lie in the domain of one attribute. A relation $J$ satisfies it
  when $\alpha(a) = \alpha(b)$ for every valuation $\alpha$ on $I$ with $\alpha(I) \subseteq J$.

A dependency over $U$ is typed or untyped as $U$ is. For a finite set $\Sigma$ of dependencies over $U$ and a dependency
$\sigma$ over $U$, $\Sigma$ *implies* $\sigma$, written $\Sigma \models \sigma$, when every relation that satisfies each
member of $\Sigma$ satisfies $\sigma$, and $\Sigma$ *finitely implies* $\sigma$, written $\Sigma \models_f \sigma$, when
every finite relation that satisfies each member of $\Sigma$ satisfies $\sigma$. For a class of dependencies, the
implication problem asks, given a finite set $\Sigma$ and a dependency $\sigma$ of the class, whether
$\Sigma \models \sigma$, and the finite implication problem asks whether $\Sigma \models_f \sigma$.

## Sources

- M. Y. Vardi, *The implication and finite implication problems for typed template dependencies*, J. Comput. System Sci. 28 (1984) 3–28; author's copy <https://www.cs.rice.edu/~vardi/papers/pods82rj.pdf>, Sections 2.1–2.4 (pp. 5–7).
