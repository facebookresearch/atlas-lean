# Abadi–Lamport circular assume–guarantee composition theorem

Mutually dependent safety specifications compose without unsound circularity when each component upholds its guarantee one step beyond its environment assumption and the stutter-extendable safety conjunction discharges every local environment assumption.

Let $n \ge 1$, let $E, E_1, \dots, E_n, M_1, \dots, M_n \subseteq \Sigma^\omega$ be properties over a state space $\Sigma$, and let $\mathcal{C}(\cdot)$ and $\xrightarrow{+}$ denote [safety closure and the strict assume–guarantee operator](safety-closure-and-assume-guarantee-composition.md). Assume that:

1. **Nonempty assumptions and safety closure:** each $E_i$ is nonempty ($\varepsilon \in \mathrm{Pref}(E_i)$), and $E, M_1, \dots, M_n$ are stutter-extendable safety properties ($E = \mathcal{C}(E)$, $M_i = \mathcal{C}(M_i)$, and every nonempty prefix $\rho = (s_0, \dots, s_{k-1})$ in $\mathrm{Pref}(E)$ or $\mathrm{Pref}(M_i)$ extends via $\rho \cdot s_{k-1}^\omega$ inside the same property);
2. **Circular assumption discharge:** for every $i \in \{1, \dots, n\}$,

$$
E \cap \bigcap_{j=1}^n M_j \subseteq E_i.
$$

**Theorem.** Under hypotheses 1 and 2,

$$
\bigcap_{i=1}^n (E_i \xrightarrow{+} M_i) \subseteq \Bigl(E \xrightarrow{+} \bigcap_{i=1}^n M_i\Bigr).
$$

In particular, every trace $\sigma \in E \cap \bigcap_{i=1}^n (E_i \xrightarrow{+} M_i)$ satisfies $\sigma \in \bigcap_{i=1}^n M_i$.

**Proof.** Fix $\sigma = (s_0, s_1, \dots) \in \bigcap_{i=1}^n (E_i \xrightarrow{+} M_i)$ and $m \in \mathbb{N}$ with $\sigma|_m \in \mathrm{Pref}(E)$. We prove by induction on $k \in \{0, \dots, m\}$ that $\sigma|_{k+1} \in \mathrm{Pref}(M_i)$ for every $i$. For $k = 0$, $\varepsilon \in \mathrm{Pref}(E_i)$ and $\sigma \in (E_i \xrightarrow{+} M_i)$ give $\sigma|_1 \in \mathrm{Pref}(M_i)$ for all $i$. For $1 \le k \le m$, the induction hypothesis gives $\sigma|_k \in \mathrm{Pref}(M_j)$ for all $j$, while $\sigma|_m \in \mathrm{Pref}(E)$ implies $\sigma|_k \in \mathrm{Pref}(E)$. By stutter-extendability, $\tau = (s_0, \dots, s_{k-1}, s_{k-1}, \dots)$ lies in $E \cap \bigcap_{j=1}^n M_j \subseteq E_i$, so $\sigma|_k = \tau|_k \in \mathrm{Pref}(E_i)$ and therefore $\sigma|_{k+1} \in \mathrm{Pref}(M_i)$ for every $i$. At $k = m$, stutter-extendability again puts $\sigma|_{m+1} \cdot s_m^\omega \in \bigcap_{i=1}^n M_i$, so $\sigma|_{m+1} \in \mathrm{Pref}(\bigcap_{i=1}^n M_i)$. Because $\bigcap_{i=1}^n M_i$ is a safety property, the prefix condition also establishes $\sigma \in E \implies \sigma \in \bigcap_{i=1}^n M_i$.

Stutter-extendability (or an equivalent joint-prefix compatibility condition) is essential: for distinct symbols $a, b, c \in \Sigma$, taking $E = \Sigma^\omega$, $M_1 = \{a^\omega\}$, $M_2 = \{a b^\omega\}$ (not stutter-extendable), and $E_1 = E_2 = \{b^\omega\}$ satisfies hypothesis 2 vacuously since $M_1 \cap M_2 = \emptyset$, yet $a c^\omega$ satisfies both $E_i \xrightarrow{+} M_i$ while failing $E \xrightarrow{+} (M_1 \cap M_2)$.

## Depends on

- [Safety closure and the strict assume–guarantee operator](safety-closure-and-assume-guarantee-composition.md)

## Proof depends on

- [Safety closure and the strict assume–guarantee operator](safety-closure-and-assume-guarantee-composition.md)

## Sources

- M. Abadi and L. Lamport, "Conjoining specifications", *ACM Transactions on Programming Languages and Systems* 17(3):507–535, 1995, Section 3, <https://doi.org/10.1145/203095.201069>
- M. Abadi and L. Lamport, "Composing specifications", *ACM Transactions on Programming Languages and Systems* 15(1):73–132, 1993, Section 3, <https://doi.org/10.1145/151646.151649>
