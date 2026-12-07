# McMillan circular compositional verification rule

McMillan's circular compositional rule breaks mutual dependencies among an indexed family of component invariants by combining strict temporal precedence over earlier time steps with a well-founded ordering within each time step, justifying global invariance by lexicographic induction.

Let $\Sigma$ be a state space, let $(I, \prec)$ be a well-founded strict partial order on an index set $I$ of component obligations, and for each $i \in I$ let $P_i \subseteq \Sigma^\omega \times \mathbb{N}$ be a time-indexed trace predicate (writing $\sigma, t \models P_i$ for $(\sigma, t) \in P_i$). Define McMillan's strict-precedence temporal operator $(p \triangleright q)$ at time $t \in \mathbb{N}$ along $\sigma \in \Sigma^\omega$ by

$$
\sigma, t \models (p \triangleright q) \iff \bigl((\forall t' < t,\; \sigma, t' \models p) \implies \sigma, t \models q\bigr),
$$

the pointwise temporal counterpart of the [strict assume–guarantee operator](safety-closure-and-assume-guarantee-composition.md). Write $P_{\mathrm{all}}$ for the conjunction $\bigwedge_{j \in I} P_j$ (so $\sigma, t \models P_{\mathrm{all}} \iff \forall j \in I,\; \sigma, t \models P_j$) and $P_{\prec i}$ for $\bigwedge_{j \prec i} P_j$.

**Theorem (McMillan circular compositional rule).** Fix a trace $\sigma \in \Sigma^\omega$ (for instance any trace of a system under a global environment assumption $\forall t,\; \sigma, t \models E$). Suppose that for every $i \in I$ and every $t \in \mathbb{N}$,

$$
\sigma, t \models \bigl(P_{\mathrm{all}} \mathbin{\triangleright} (P_{\prec i} \to P_i)\bigr).
$$

Then $\sigma, t \models P_i$ for every $i \in I$ and every $t \in \mathbb{N}$.

**Proof.** The lexicographic product order $(t', j) <_{\mathrm{lex}} (t, i) \iff t' < t \lor (t' = t \land j \prec i)$ on $\mathbb{N} \times I$ is well-founded because both $(\mathbb{N}, <)$ and $(I, \prec)$ are well-founded. For any $(t, i) \in \mathbb{N} \times I$, every premise pair $(t', j)$ with $t' < t$ and every pair $(t, j)$ with $j \prec i$ satisfies $(t', j) <_{\mathrm{lex}} (t, i)$; by well-founded induction, $\forall t' < t,\; \sigma, t' \models P_{\mathrm{all}}$ and $\sigma, t \models P_{\prec i}$, whence the hypothesis yields $\sigma, t \models P_i$.

Setting $\prec = \emptyset$ recovers purely temporal step-by-step induction (parallel to the [Abadi–Lamport composition theorem](abadi-lamport-circular-assume-guarantee-theorem.md)), while a nontrivial well-founded $\prec$ permits zero-delay combinational dependencies within the same clock cycle without combinational cycles. Without well-foundedness of $\prec$, the rule is unsound (an infinite descending chain in $\prec$ makes the premise vacuous even when every $P_i$ is false).

## Depends on

- [Safety closure and the strict assume–guarantee operator](safety-closure-and-assume-guarantee-composition.md)
- [Abadi–Lamport circular assume–guarantee composition theorem](abadi-lamport-circular-assume-guarantee-theorem.md)

## Proof depends on

- [Safety closure and the strict assume–guarantee operator](safety-closure-and-assume-guarantee-composition.md)

## Sources

- K. L. McMillan, "A compositional rule for hardware design refinement", *CAV 1997*, LNCS 1254, Springer, 1997, pp. 24–35, Section 2, <https://doi.org/10.1007/3-540-63166-6_6>
- K. L. McMillan, "Verification of infinite state systems by compositional model checking", *CHARME 1999*, LNCS 1703, Springer, 1999, pp. 219–234, Section 2, <https://doi.org/10.1007/3-540-48153-2_17>
