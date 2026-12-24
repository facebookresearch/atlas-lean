# Basic-update weakest preconditions in Iris

Use the [ML-like heap language](iris-heap-language.md), with locations $\mathrm{Loc}$
and values $\mathrm{Val}$. The weakest precondition here uses basic updates, not
the fancy updates of the [masked definition](../iris-weakest-preconditions.md).

Include the camera $\mathrm{AUTH}(\mathrm{Loc} \xrightarrow{fin} \mathrm{EX}(\mathrm{Val}))$
in the global ghost state. At a fixed ghost name $\gamma_{\mathrm{HEAP}}$, write
$H(\sigma) = [\bullet\sigma]^{\gamma_{\mathrm{HEAP}}}$ for ownership of the authoritative
heap, representing each value $v$ of the finite map $\sigma$ by $\mathrm{ex}(v)$.
Write $U(P)$ for the basic update of $P$, $\triangleright$ for later, $\ast$ for separating
conjunction and $\mathrel{-\!\ast}$ for separating implication.

For an expression $e$ and a postcondition $\Phi : \mathrm{Val} \to \mathit{iProp}$ assigning
an Iris proposition to each value, define $\mathrm{wp}\ e\ \{\Phi\}$ by guarded recursion.
For a value $v$ set $\mathrm{wp}\ v\ \{\Phi\} \triangleq U(\Phi(v))$. For a non-value $e$ set

$$
\mathrm{wp}\ e\ \{\Phi\} \triangleq
\forall \sigma.\ H(\sigma) \mathrel{-\!\ast}
U\bigl(\mathrm{red}(e,\sigma) \wedge \triangleright C(e,\sigma,\Phi)\bigr),
$$

where $\mathrm{red}(e,\sigma)$ means that a thread step is possible and the continuation is

$$
\begin{aligned}
C(e,\sigma,\Phi) \triangleq {} &\forall e',\sigma',F.\quad
  \bigl((e,\sigma) \to_t (e',\sigma',F)\bigr) \mathrel{-\!\ast} \\
 & U\Bigl(H(\sigma') \ast \mathrm{wp}\ e'\ \{\Phi\} \ast
 \mathop{\ast}_{f \in F} \mathrm{wp}\ f\ \{v.\,\mathrm{True}\}\Bigr).
\end{aligned}
$$

The quantifiers range over heaps $\sigma,\sigma'$, expressions $e'$ and lists $F$ of
forked expressions. The iterated separating conjunction takes one factor per list
entry and is $\mathrm{True}$ for an empty list. Only the continuing thread keeps
$\Phi$; each new thread has the constant true postcondition.

## Depends on

- [Thread steps in the Iris heap language](iris-heap-language.md)
- [Iris language interface and reducibility](../iris-weakest-preconditions.md)
- [Iris base logic](../../iris-base-logic/iris-base-logic.md)
- [Basic update modality](../../iris-base-logic/basic-update-modality.md)
- [Global ghost state and ghost ownership](../../iris-base-logic/global-ghost-state-and-ghost-ownership.md)
- [Authoritative camera](../../cameras/authoritative-camera.md)
- [Finite partial function camera](../../cameras/finite-partial-function-camera.md)
- [Exclusive camera](../../cameras/exclusive-camera.md)
- [Guarded fixed points](../../iris-base-logic/guarded-fixed-points-of-uniform-predicates.md)

## Proof depends on

- [Guarded fixed points](../../iris-base-logic/guarded-fixed-points-of-uniform-predicates.md)

## Sources

- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, [*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), *Journal of Functional Programming* 28, e20 (2018), §6.3.2–6.3.4 (pp. 47–49, authoritative heap and the definition with fork on p. 49), §3.2 (pp. 19–20, ghost ownership), Figure 11 (p. 36, unit of separating conjunction), §§5.4–5.6 (pp. 39–41, modalities and recursion), §6.1 (pp. 44–45, language) and §7.3 (pp. 59–60, comparison with the masked definition).
