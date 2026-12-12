# Behavioral characterization of consistent planning

*Trees.* Let $\Omega$ be a state space with an algebra $\Sigma$, $X$ a connected separable space of outcomes, and $\mathcal F_0, \dots, \mathcal F_T$ ($0 \le T < \infty$) progressively finer finite partitions of $\Omega$ with $\mathcal F_0 = \{\Omega\}$ and $\mathcal F_t \subseteq \Sigma$; $\mathcal F_t(\omega)$ is the cell containing $\omega$ and $(t, \omega)$ is a *node*. Let $F_T(\omega) = F_T = X$. For $t = T-1, \dots, 0$: $A_t(\omega)$ is the set of $\mathcal F_{t+1}$-measurable maps $a$ on $\mathcal F_t(\omega)$ with $a(\omega') \in F_{t+1}(\omega')$ (*actions*); $F_t(\omega)$ is the set of nonempty finite subsets of $A_t(\omega)$ (*trees*); $F_t = \bigcup_\omega F_t(\omega)$. A *history* from $(t, \omega)$ is $h = [t, \omega, \mathbf a]$ with $\mathbf a = \emptyset$ or $\mathbf a = (a_t, \dots, a_\tau)$, $t \le \tau \le T-1$, $a_t \in A_t(\omega)$ and $a_{\bar t} \in a_{\bar t - 1}(\omega)$; it is *terminal* if $t + |\mathbf a| = T$ and *initial* if $\mathbf a = \emptyset$; $\mathbf a \cup a_{\tau+1}$ appends an action. $h = [t', \omega', \mathbf a]$ is *consistent* with $f \in F_t(\omega)$ if $t' = t$, $\omega' \in \mathcal F_t(\omega)$, and $\mathbf a = \emptyset$ or $a_t \in f$; the *continuation tree* is $f(h) = f$ if $\mathbf a = \emptyset$ and $f(h) = a_\tau(\omega')$ otherwise. A *plan* is a tree with $|f(h)| = 1$ for every consistent history; $F^p_t(\omega)$ is the set of plans in $F_t(\omega)$. For $f \in F_t$, a consistent $h = [t, \omega, \mathbf a]$ and $g \in F_{t+|\mathbf a|}(\omega)$, the *composite tree* $g_h f$ is $g$ if $\mathbf a = \emptyset$; otherwise, with $\mathbf a = (a_t, \dots, a_\tau)$, let $\bar a_\tau(\omega') = g$ for $\omega' \in \mathcal F_{\tau+1}(\omega)$ and $\bar a_\tau(\omega') = a_\tau(\omega')$ for other $\omega' \in \mathcal F_\tau(\omega)$; inductively, for $\bar t = \tau - 1, \dots, t$,

$$\bar a_{\bar t}(\omega') = \{\bar a_{\bar t+1}\} \cup (a_{\bar t}(\omega') \setminus \{a_{\bar t+1}\})$$

for $\omega' \in \mathcal F_{\bar t+1}(\omega)$ and $\bar a_{\bar t}(\omega') = a_{\bar t}(\omega')$ for other $\omega' \in \mathcal F_{\bar t}(\omega)$; then $g_h f = \{\bar a_t\} \cup (f \setminus \{a_t\})$.

*Preferences.* A *conditional preference system* (CPS) is a family $(\succsim_{t,\omega})_{0 \le t < T, \omega \in \Omega}$ of binary relations, $\succsim_{t,\omega}$ on $F_t(\omega)$, with $\succsim_{t,\omega} = \succsim_{t,\omega'}$ whenever $\omega' \in \mathcal F_t(\omega)$. A single action $a$ is identified with the tree $\{a\}$.

*Consistent planning.* For $f \in F_t(\omega)$: for terminal consistent $h$, $\mathrm{CP}_f(h) = \{f(h)\}$; inductively, if $h = [t, \omega, \mathbf a]$ is consistent with $f$ and $\mathrm{CP}_f([t, \omega', \mathbf a \cup a])$ is defined for every $\omega' \in \mathcal F_{t+|\mathbf a|}(\omega)$ and $a \in f(h)$, let

$$\mathrm{CP}^0_f(h) = \{b \in A_{t+|\mathbf a|}(\omega) : \exists a \in f(h)\ \forall \omega' \in \mathcal F_{t+|\mathbf a|}(\omega),\ b(\omega') = \{a_{+1,\omega'}\} \text{ for some } a_{+1,\omega'} \in \mathrm{CP}_f([t, \omega', \mathbf a \cup a])\}$$

and

$$\mathrm{CP}_f(h) = \{b \in \mathrm{CP}^0_f(h) : \{b\} \succsim_{t+|\mathbf a|,\omega} \{a\} \text{ for all } a \in \mathrm{CP}^0_f(h)\}.$$

The *next-period commitment version* of $f \in F_t(\omega)$ is

$$\{b \in A_t(\omega) : \exists a \in f\ \forall \omega' \in \mathcal F_t(\omega)\ \exists a_{+1,\omega'} \in a(\omega'),\ b(\omega') = \{a_{+1,\omega'}\}\}.$$

The axioms, for all $f \in F_t$ and histories $h = [t, \omega, \mathbf a]$ consistent with $f$:

- Axiom 10, Sophistication: if $\mathbf a \ne \emptyset$, $g \subset f(h)$, and $\{b\} \succ_{t+|\mathbf a|,\omega} \{w\}$ for all $b \in g$ and $w \in f(h) \setminus g$, then $f \sim_{t,\omega} g_h f$.
- Axiom 11, Weak commitment: if for all $a \in f(h)$, all $\omega' \in \mathcal F_{t+|\mathbf a|}(\omega)$ and all $a_{+1}, b_{+1} \in a(\omega')$, $\{a_{+1}\} \sim_{t+|\mathbf a|+1,\omega'} \{b_{+1}\}$, then $f \sim_{t,\omega} g_h f$, where $g$ is the next-period commitment version of $f(h)$.
- Axiom 12, Strategic rationality: for $f, g \in F_t(\omega)$ with $f \subset g$, if $\{b\} \succsim_{t,\omega} \{w\}$ for all $b \in f$ and $w \in g$, then $f \sim_{t,\omega} g$.

**Theorem.** Let $(\succsim_{t,\omega})$ be a CPS such that every $\succsim_{t,\omega}$ is a weak order on $F^p_t(\omega)$. The following are equivalent: (i) every $\succsim_{t,\omega}$ is a weak order on all of $F_t(\omega)$, and Axioms 10–12 hold; (ii) for every node $(t, \omega)$, every tree $f \in F_t(\omega)$ and every $a \in \mathrm{CP}_f([t, \omega, \emptyset])$, $f \sim_{t,\omega} \{a\}$.

*Formalization note.* The declaration indexes nodes by information cells and periods remaining, so conditional preferences agree within a cell; partitions have nonempty cells, the outcome space is nonempty, and all trees are admissible (every nonterminal continuation is a nonempty finite action set). A plan constrains only nonterminal histories. Terminal continuations are outcomes, so committing to an outcome leaves it unchanged, and no preference is imposed at the terminal period: Weak commitment is stated only where the next-period preference exists, and at the last decision period its replacement is the original continuation. Sophistication takes $g$ to be a proper subset of $f(h)$. Strict preference is the forward weak comparison without the reverse, a weak order is complete and transitive on its domain, and no nonemptiness of the consistent-planning set is assumed.

## Expansion

Proof prerequisites:

None: the proof uses only the definitions on this page.

## Sources

- M. Siniscalchi, "Dynamic choice under ambiguity", *Theoretical Economics* 6 (2011), 379–421, <https://doi.org/10.3982/TE571>, Section 3.1 (Definitions 1–2, plans), Section 3.2 (composite trees), Section 3.3 (Definition 3), Section 4.3 (Definition 5, Axiom 10, Definition 6, Axioms 11–12, Theorem 2). 387–398. The page states the condition for $t < T$, the periods at which a CPS has relations.
