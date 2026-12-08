# Signals as partitions and strengthened comparisons

Let $\Omega$ be a finite set of states with an interior prior $\mu_0$, and let $x$ be uniform on $[0, 1]$, independent of $\omega$. A *signal* is a finite partition $\pi$ of $\Omega \times [0, 1]$ into nonempty Lebesgue-measurable sets, its *realizations*; realization $s$ has conditional probability $p(s \mid \omega) = \lambda(\{x : (\omega, x) \in s\})$ and, when it has positive probability, induces the posterior $\mu_s$. The *experiment* $\langle \pi \rangle$ is the distribution of the induced posterior; experiments are ordered by $\tau \succsim \tau'$ when $\tau$ is a mean-preserving spread of $\tau'$, and $\pi \sim \pi'$ when $\langle \pi \rangle = \langle \pi' \rangle$. A signal $\pi$ *refines* $\pi'$, written $\pi\, R\, \pi'$, if every realization of $\pi$ is a subset of one of $\pi'$; $\pi \vee \pi'$ is the coarsest common refinement and $\underline\pi = \{\Omega \times [0, 1]\}$ the trivial signal.

A *decision problem* $D = (A, u)$ has a compact action set $A$ and a continuous $u : A \times \Omega \to \mathbb{R}$; the value of $\pi$ in $D$ is

$$
\mathbb{E}_{\mu \sim \langle \pi \rangle}[\max_a \mathbb{E}_{\omega \sim \mu}u(a, \omega)].
$$

For a class $\mathbb D$ of decision problems, $\pi\, V_{\mathbb D}\, \pi'$ if $\pi$ has at least the value of $\pi'$ in every $D \in \mathbb D$; $B = V_{\mathbb D}$ for the class of all decision problems is the *Blackwell relation*, and $\pi\, B\, \pi'$ if and only if $\langle \pi \rangle \succsim \langle \pi' \rangle$. The class $\mathbb D$ is *discriminating* if for any distinct $\omega, \omega'$ some $(A, u) \in \mathbb D$ has $\arg\max_a u(a, \omega) \cap \arg\max_a u(a, \omega') = \emptyset$.

For a relation $\mathcal P$ on signals, its *strengthening* $\overline{\mathcal P}$ is defined by $\pi\, \overline{\mathcal P}\, \pi'$ if $(\pi \vee \hat\pi)\, \mathcal P\, (\pi' \vee \hat\pi)$ for every signal $\hat\pi$; $\overline B$ is *strong Blackwell dominance*. For relations, $\mathcal P \subseteq \mathcal P'$ means that $\pi\, \mathcal P\, \pi'$ implies $\pi\, \mathcal P'\, \pi'$. Then:

1. $\overline{\mathcal P} \subseteq \mathcal P$, $\overline{\overline{\mathcal P}} = \overline{\mathcal P}$, and $\mathcal P \subseteq \mathcal P'$ implies $\overline{\mathcal P} \subseteq \overline{\mathcal P'}$;
2. if $\overline{\mathcal Q} \subseteq \mathcal P \subseteq \mathcal Q$, then $\overline{\mathcal P} = \overline{\mathcal Q}$.

## Proof

For 1, take $\hat\pi = \underline\pi$; for idempotence, $\pi\, \overline{\mathcal P}\, \pi'$ gives

$$
(\pi \vee \hat\pi \vee \tilde\pi)\, \mathcal P\, (\pi' \vee \hat\pi \vee \tilde\pi)
$$

for all $\hat\pi, \tilde\pi$, as $\hat\pi \vee \tilde\pi$ is a signal; monotonicity is immediate. For 2, $\overline{\mathcal Q} \subseteq \mathcal P$ gives

$$
\overline{\mathcal Q} = \overline{\overline{\mathcal Q}} \subseteq \overline{\mathcal P},
$$

and $\mathcal P \subseteq \mathcal Q$ gives $\overline{\mathcal P} \subseteq \overline{\mathcal Q}$.

## Depends on

None: the page introduces every object it uses.

## Proof depends on

None: the argument is self-contained.

## Sources

- B. Brooks, A. Frankel and E. Kamenica, "Comparisons of signals", *American Economic Review* 114(9) (2024), 2981–3006, <https://doi.org/10.1257/aer.20230430>: Section I (pp. 2984–2985: experiments, signals, realizations and posteriors, refinement, the join, and inclusion of relations), Section II.A (p. 2985: decision problems, value and the Blackwell relation), Section III.C (p. 2993: restricted Blackwell relations and discriminating classes), Section IV (pp. 2993–2994: strengthening and its properties (i)–(iii)) and Lemma 1 (p. 2995).
