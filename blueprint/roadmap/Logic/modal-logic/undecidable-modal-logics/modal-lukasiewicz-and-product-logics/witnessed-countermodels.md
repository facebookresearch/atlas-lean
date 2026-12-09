# Countermodels to global standard Łukasiewicz modal consequence can be taken witnessed

Let $K\mathrm{Ł}$ be the class of safe $[0,1]_{\mathrm{Ł}}$-Kripke models over the standard MV-algebra $[0,1]_{\mathrm{Ł}}$. Call a model $\mathfrak{M} = \langle W, R, e \rangle$ in $K\mathrm{Ł}$ *witnessed* if for every many-valued modal formula $\varphi$, every $\triangledown \in \{\square, \lozenge\}$ and every world $v \in W$ that has a successor, there is a world $w$ with $Rvw$ and $e(v, \triangledown\varphi) = e(w, \varphi)$. Let $\Gamma \cup \{\varphi\}$ be a finite set of many-valued modal formulas such that $\Gamma \nvdash_{K\mathrm{Ł}} \varphi$. Then there are a witnessed model $\mathfrak{M} = \langle W, R, e \rangle$ in $K\mathrm{Ł}$ and a world $v \in W$ such that $\mathfrak{M} \models \Gamma$ and $e(v, \varphi) < 1$.

The page assumes that the witnessing condition is required only at worlds that have a successor.

## Remarks

The source defines witnessed Kripke models as "those for which, for every modal formula $\triangledown\varphi$ (with $\triangledown \in \{\square, \lozenge\}$) and every world $v$ there is some world $w$ such that $Rvw$ and $e(v, \triangledown\varphi) = (w, \varphi)$." (p. 1595), and states: "Lemma 4.6. If $\Gamma \nvdash_{K\mathrm{Ł}} \varphi$ there is a witnessed standard Łukasiewicz Kripke model $\mathfrak{M}$ and $v \in W$ such that $\Gamma \nvdash_{\langle \mathfrak{M}, v \rangle} \varphi$." (p. 1595). Of the witnesses it picks in such a model in the proof of Lemma 4.7, it writes: "Observe that if there is some $i \in \mathbb{N}$ for which the worlds in $W_i$ do not have successors, $W_j = \emptyset$ for any $j > i$." (p. 1596). The page requires witnesses only at worlds that have a successor.

## Depends on

- [The standard MV-algebra](standard-mv-algebra.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Global consequence in many-valued Kripke models](../modal-many-valued-logics/global-consequence.md)

## Proof depends on

None.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §4.1, the definition of witnessed Kripke models, Lemma 4.6 and its proof (p. 1595). Its numbering agrees with the [author's preprint (version 2)](https://arxiv.org/abs/2101.08767v2).
