# Freeze LTL with quasi-ordered attributes

Freeze LTL with quasi-ordered attributes is a temporal logic on finite data words whose positions carry a letter and a data value for each attribute. A freeze quantifier $\downarrow^x$ stores the values of $x$ and of every attribute below it, and a check $\uparrow^x$ compares them with the current position.

**Data words.** Fix a type $\Sigma$ of letters, a type $\Delta$ of data values and a type $A$ of attributes with a preorder $\sqsubseteq$ (reflexive and transitive). An *$A$-attributed data word* is a nonempty finite word $w = (a_0, \mathbf{d}_0) \cdots (a_n, \mathbf{d}_n) \in (\Sigma \times \Delta^A)^+$, indexed from $0$. For $x \in A$ let $\mathrm{cl}(x) = \{y \in A : y \sqsubseteq x\}$. A *partial valuation* is an attribute $x$, its root, together with values $\mathbf{d} : \mathrm{cl}(x) \to \Delta$; for a valuation $\mathbf{d} \in \Delta^A$, $\mathbf{d}|_x$ is its restriction to $\mathrm{cl}(x)$. Two partial valuations $\mathbf{d}, \mathbf{d}'$ are *equivalent*, $\mathbf{d} \simeq \mathbf{d}'$, if some order isomorphism $h : \mathrm{dom}(\mathbf{d}) \to \mathrm{dom}(\mathbf{d}')$ satisfies $\mathbf{d}(y) = \mathbf{d}'(h(y))$ for every $y$.

**Syntax and semantics.** Formulas of $\mathrm{LTL}^{\downarrow}_A$ are $\varphi ::= a \mid \neg\varphi \mid \varphi \wedge \varphi \mid X\varphi \mid \varphi \mathbin{U} \varphi \mid {\downarrow^x}\varphi \mid {\uparrow^x}$ with $a \in \Sigma$ and $x \in A$. For a position $i$ of $w$ and a register $r$, either empty or a stored partial valuation: $(w, i, r) \models a$ iff $a_i = a$; negation and conjunction are as usual; $(w, i, r) \models X\varphi$ iff $i < n$ and $(w, i+1, r) \models \varphi$; $(w, i, r) \models \varphi \mathbin{U} \psi$ iff for some $k$ with $i \leq k \leq n$, $(w, k, r) \models \psi$ and $(w, j, r) \models \varphi$ for all $i \leq j < k$;

$$
(w, i, r) \models {\downarrow^x}\varphi \iff (w, i, \mathbf{d}_i|_x) \models \varphi,
$$

and $(w, i, r) \models {\uparrow^x}$ iff $r$ is a stored partial valuation $\mathbf{d}$ with root $z$ and $\mathbf{d}|_y \simeq \mathbf{d}_i|_x$ for some $y \sqsubseteq z$.

A formula is a *sentence* if every check lies in the scope of a freeze quantifier. A word $w$ satisfies $\varphi$, $w \models \varphi$, if $\varphi$ is a sentence and $(w, 0, r) \models \varphi$ for the empty register $r$. A formula is *satisfiable* over $\Delta$ if some nonempty finite data word satisfies it.

**Tree-quasi-orderings.** $(A, \sqsubseteq)$ is a *tree-quasi-ordering* if for every $z \in A$ any two attributes of $\mathrm{cl}(z)$ are comparable.

## Sources

- N. Decker and D. Thoma, "On freeze LTL with ordered attributes", in *Foundations of Software Science and Computation Structures (FoSSaCS 2016)*, Lecture Notes in Computer Science 9634, Springer, 2016, pp. 269–284, doi:10.1007/978-3-662-49630-5_16; read as arXiv:1504.06355v2 (extended version), <https://arxiv.org/abs/1504.06355v2>: the section "Semantics and Undecidability of LTL↓qo" (attributed data words, restrictions to downward closures, the equivalence of partial valuations, the semantics, and tree-quasi-orderings).
