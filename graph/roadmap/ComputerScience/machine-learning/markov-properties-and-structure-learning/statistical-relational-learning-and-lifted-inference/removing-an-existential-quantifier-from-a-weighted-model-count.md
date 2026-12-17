# Removing an existential quantifier from a weighted first-order model count

Replacing the first existential quantifier of a prenex sentence by a universal one, at the price of one fresh relation symbol with true weight $1$ and false weight $-1$, leaves every [weighted first-order model count](weighted-first-order-model-count.md) unchanged.

**Lemma.** Let $(\sigma, \mathbf w, \bar{\mathbf w})$ be a weighted vocabulary and let

$$\Phi = \forall x_1 \cdots \forall x_{i-1}\, \exists x_i\, \varphi(x_1, \dots, x_i)$$

be a sentence over $\sigma$ in prenex normal form, with distinct bound variables $x_1, \dots, x_k$, whose first existential quantifier is the one on $x_i$, where $\varphi = Q_{i+1} x_{i+1} \cdots Q_k x_k\, \Psi$ with $\Psi$ quantifier-free. Write $\bar x = (x_1, \dots, x_{i-1})$. Add to $\sigma$ a relation symbol $A$ of arity $i-1$ that does not occur in $\sigma$, with weights $w(A) = 1$ and $\bar w(A) = -1$, and keep the weights of the symbols of $\sigma$. Let

$$\Phi' = \forall \bar x\, \big((\exists x_i\, \varphi(\bar x, x_i)) \Rightarrow A(\bar x)\big),$$

equivalently $\Phi' = \forall \bar x\, \forall x_i\, \big(\neg\varphi(\bar x, x_i) \lor A(\bar x)\big)$. Then for every $n \ge 1$,

$$\mathrm{WFOMC}(\Phi, n, \mathbf w, \bar{\mathbf w}) = \mathrm{WFOMC}(\Phi', n, \mathbf w', \bar{\mathbf w}'),$$

where $(\mathbf w', \bar{\mathbf w}')$ are the extended weights.

## Depends on

- [Weighted first-order model count](weighted-first-order-model-count.md)

## Proof depends on

None.

## Sources

- P. Beame, G. Van den Broeck, E. Gribkoff and D. Suciu, "Symmetric weighted first-order model counting", in *Proceedings of the 34th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2015)*, ACM, 2015, 313–328, [doi:10.1145/2745754.2745760](https://doi.org/10.1145/2745754.2745760); locators in [arXiv:1412.1505v3](https://arxiv.org/abs/1412.1505v3). Appendix A.1, "Proof of Lemma 3.3: Removing Exists", manuscript p. 13 (the single elimination step and its proof); §3.1, p. 5, Lemma 3.3 and the paragraph after it (the arity $|\bar x|$ of the fresh symbol).
