# Fine extender sequences and premice

Premice are the levels of the canonical inner models $L[\vec E]$ for large cardinals: Jensen-hierarchy models built over a coherent sequence of partial extenders, subject to fine-structural soundness.

**The $J$-hierarchy over a predicate.** For a set or class $A$, put $J^A_0 = \emptyset$, $J^A_\lambda = \bigcup_{\alpha < \lambda} J^A_\alpha$ for limit $\lambda$, and let $J^A_{\alpha+1}$ be the closure of $J^A_\alpha \cup \{J^A_\alpha\}$ under the rudimentary functions and $x \mapsto A \cap x$. For a sequence $\vec E$ write $J^{\vec E}_\alpha$ for $J^A_\alpha$ with $A = \{ (\beta, z) : z \in E_\beta \}$. $A$ is *acceptable at* $\alpha$ if for all $\beta < \alpha$ and all $\kappa$, if $\mathcal P(\kappa) \cap (J^A_{\beta+1} \setminus J^A_\beta) \neq \emptyset$ then $J^A_{\beta+1} \models |J^A_\beta| \le \kappa$.

**Indexing.** Let $E$ be a pre-extender over $M$ with $M \models$ “$\kappa^+$ exists”, $\kappa = \operatorname{crit}(E)$, $\nu = \nu(E)$, and $\eta = (\nu^+)^{\operatorname{Ult}(M,E)}$ in the wellfounded part. The *trivial completion* $E^*$ of $E$ is the $(\kappa, \eta)$ pre-extender derived from $E$; it is equivalent to $E$, since $\nu(E^*) = \nu$ and $E^* \restriction \nu = E \restriction \nu$, and it is $E^*$ that extender sequences place at index $\eta$. $E$ is *of type Z* if $\nu(E) = \lambda + 1$ for a limit $\lambda$ with $\lambda = \nu(E \restriction \lambda)$ and $(\lambda^+)^{\operatorname{Ult}(M,E)} = (\lambda^+)^{\operatorname{Ult}(M, E\restriction\lambda)}$.

**Definition.** A *fine extender sequence* is a sequence $\vec E$ such that for each $\alpha \in \operatorname{dom}(\vec E)$, $\vec E$ is acceptable at $\alpha$, and either $E_\alpha = \emptyset$ or $E_\alpha$ is a $(\kappa, \alpha)$ pre-extender over $J^{\vec E}_\alpha$ for some $\kappa$ with $J^{\vec E}_\alpha \models$ “$\kappa^+$ exists”, such that, with $i : J^{\vec E}_\alpha \to \operatorname{Ult}(J^{\vec E}_\alpha, E_\alpha)$ the canonical embedding:

1. $E_\alpha$ is the trivial completion of $E_\alpha \restriction \nu(E_\alpha)$, and is not of type Z;
2. (*coherence*) $i(\vec E \restriction \kappa) \restriction \alpha = \vec E \restriction \alpha$ and $i(\vec E \restriction \kappa)_\alpha = \emptyset$;
3. (*initial segment condition*) for every $\eta$ with $(\kappa^+)^{J^{\vec E}_\alpha} \le \eta < \nu(E_\alpha)$, $\eta = \nu(E_\alpha \restriction \eta)$ and $E_\alpha \restriction \eta$ not of type Z, either (a) some $\gamma < \alpha$ has $E_\gamma$ the trivial completion of $E_\alpha \restriction \eta$, or (b) $E_\eta \neq \emptyset$ and, with $j : J^{\vec E}_\eta \to \operatorname{Ult}(J^{\vec E}_\eta, E_\eta)$ canonical and $\mu = \operatorname{crit}(j)$, some $\gamma < \alpha$ has $j(\vec E \restriction \mu)_\gamma$ the trivial completion of $E_\alpha \restriction \eta$.

A *potential premouse* is a structure $\mathcal J^{\vec E}_\alpha = (J^{\vec E}_\alpha, \in, \vec E \restriction \alpha, E_\alpha)$ with $\vec E$ a fine extender sequence. It is *active* if $E_\alpha \neq \emptyset$ and *passive* otherwise. Its *initial segments* are the $\mathcal J^{\vec E}_\beta$ for $\beta \le \alpha$, written $\mathcal N \trianglelefteq \mathcal M$ (proper: $\beta < \alpha$, $\mathcal N \triangleleft \mathcal M$). A *premouse* is a potential premouse all of whose proper initial segments are $\omega$-sound.

**Soundness, first level.** Let $\mathcal M$ be a potential premouse with $\Sigma_0$ code $C_0(\mathcal M)$. Its *$\Sigma_1$ projectum* $\rho_1(\mathcal M)$ is the least $\alpha$ such that some boldface $\Sigma_1^{C_0(\mathcal M)}$ subset of $\alpha$ is not in $C_0(\mathcal M)$. Its *first standard parameter* $p_1(\mathcal M)$ is the lexicographically least finite decreasing sequence of ordinals $p$ such that some $\Sigma_1^{C_0(\mathcal M)}(\{p\})$ set $A$ has $A \cap \rho_1(\mathcal M) \notin C_0(\mathcal M)$. For a structure $Q$ in the language of potential premice and $X \subseteq |Q|$, $H_1^Q(X)$ is the transitive collapse of the substructure of $Q$ whose universe consists of all $y$ such that $\{y\}$ is $\Sigma_1^Q$-definable from parameters in $X$. The *first core* is $C_1(\mathcal M) = H_1^{C_0(\mathcal M)}(\rho_1(\mathcal M) \cup \{p_1(\mathcal M)\})$. The parameter $p_1(\mathcal M) = \langle \alpha_0, \dots, \alpha_n \rangle$ is *1-universal* if every $A \subseteq \rho_1(\mathcal M)$ with $A \in C_0(\mathcal M)$ belongs to $C_1(\mathcal M)$, and *1-solid* if for every $i \le n$ and every $A$ that is $\Sigma_1^{C_0(\mathcal M)}(\{\alpha_0, \dots, \alpha_{i-1}\})$, $A \cap \alpha_i \in C_0(\mathcal M)$. $\mathcal M$ is *1-solid* if $p_1(\mathcal M)$ is 1-universal and 1-solid, and *1-sound* if it is 1-solid and $C_1(\mathcal M) = C_0(\mathcal M)$. The notions $\rho_n, p_n, C_n$ and $n$-soundness for $n > 1$ are defined in the same way from the point of view of $C_{n-1}(\mathcal M)$. $\mathcal M$ is *$\omega$-sound* if it is $n$-sound for all $n < \omega$.

## Depends on

- [Extenders and their ultrapowers](extender-over-a-transitive-model.md)
- [Mostowski collapse of an extensional set](../../axiomatic-set-theory/transitive-models-and-absoluteness/mostowski-collapse.md)

## Proof depends on

None.

## Expansion

- Missing definitions (the source defers them to Mitchell–Steel, *Fine Structure and Iteration Trees*, Lecture Notes in Logic 3, Springer, 1994, §2): the rΣ_n hierarchy, ρ_n, p_n, C_n, n-universality, n-solidity and n-soundness for n > 1, needed to make ‘ω-sound’ fully precise.
- Missing definitions: the Σ₀ code C₀(M) of an active type III potential premouse, and the amenable coding of the top extender (source Definitions 2.10–2.11 and Lemma 2.9), stated only in outline here.
- Missing definitions shared with the extender page: rudimentary functions, used for the J-hierarchy and acceptability.

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*, author's preprint dated October 26, 2006](https://math.berkeley.edu/~steel/papers/steel1.pdf): §2.2, the J-hierarchy and Definition 2.3 (pp. 9–10); trivial completion and type Z (p. 10); Definition 2.4 and Remarks 2.5 (p. 11); the note on the type-Z correction to Mitchell–Steel and Definitions 2.6–2.7 (p. 12); Definition 2.11 (p. 15); Definitions 2.12–2.14 and Definition 2.15(1) (p. 16); Definition 2.15(2)–(3) and Definition 2.16 (p. 17); Definition 2.17 (pp. 17–18); Definitions 2.18–2.19 (p. 18). Published in M. Foreman and A. Kanamori (eds.), *Handbook of Set Theory*, Springer, 2010, pp. 1595–1684, [doi:10.1007/978-1-4020-5764-9_20](https://doi.org/10.1007/978-1-4020-5764-9_20); numbering and pages were checked in the preprint only.
