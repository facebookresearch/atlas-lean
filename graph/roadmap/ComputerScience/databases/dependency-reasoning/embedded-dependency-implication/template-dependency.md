# Template and equality-generating dependencies

The universe is a finite set $U$ of attributes, and each attribute $A \in U$ comes with an infinite set
$\mathrm{DOM}(A)$ of possible values. In the *untyped* setting every attribute has the same set of values; in the
*typed* setting the value sets of two different attributes never meet. A tuple picks, for each attribute $A \in U$, a
value $w(A)$ in $\mathrm{DOM}(A)$, and $w[X]$ denotes the part of $w$ on a subset $X \subseteq U$. A relation is any
nonempty set of tuples, possibly infinite; $\mathrm{VAL}(I)$ collects the values that appear somewhere in $I$. A
valuation is a partial map on values that keeps each value inside the value set of its attribute; applied to a tuple it
acts on each entry, and a valuation on $I$ is one whose domain of definition is exactly $\mathrm{VAL}(I)$.

- A *template dependency* (td) $\langle w, I \rangle$ consists of a finite relation $I$, read as a pattern of
  hypothesis tuples, and one more tuple $w$, read as the required tuple. A relation $J$ satisfies it if each valuation
  $\alpha$ on $I$ that maps every tuple of $I$ into $J$ can be extended, without changing it on $\mathrm{VAL}(I)$, to
  the values of $w$ in such a way that the image of $w$ lies in $J$. The td is *total* if every value of $w$ already
  occurs in $I$.
- An *equality-generating dependency* (egd) $\langle a = b, I \rangle$ consists of a finite relation $I$ and two of its
  values $a$ and $b$, which in the typed setting belong to the value set of the same attribute. A relation $J$
  satisfies it if every valuation on $I$ that maps every tuple of $I$ into $J$ gives $a$ and $b$ the same image.

Dependencies over a typed universe are called typed, and those over an untyped universe untyped. Let $\Sigma$ be a
finite set of dependencies over $U$ and $\sigma$ a dependency over $U$. Then $\Sigma \models \sigma$ ($\Sigma$ implies
$\sigma$) means that $\sigma$ holds in every relation in which all members of $\Sigma$ hold, and
$\Sigma \models_f \sigma$ ($\Sigma$ finitely implies $\sigma$) means the same with only finite relations considered. For
a class of dependencies, the implication problem is to decide $\Sigma \models \sigma$ from a finite set $\Sigma$ and a
dependency $\sigma$ in the class, and the finite implication problem is to decide $\Sigma \models_f \sigma$.

## Sources

- M. Y. Vardi, *The implication and finite implication problems for typed template dependencies*, J. Comput. System Sci. 28 (1984) 3–28; author's copy <https://www.cs.rice.edu/~vardi/papers/pods82rj.pdf>, Sections 2.1–2.4 (pp. 5–7).
