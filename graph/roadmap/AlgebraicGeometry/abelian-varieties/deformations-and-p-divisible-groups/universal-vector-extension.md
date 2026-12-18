# Universal vector extension of an abelian scheme

Let $f:A\to S$ be an abelian scheme, and let $E=R^1f_*\mathcal O_A$ be the first higher direct image of its structure sheaf, a finite locally free $\mathcal O_S$-module. For a quasi-coherent $\mathcal O_S$-module $M$, write $W(M)$ for the additive fppf sheaf whose sections on $h:T\to S$ are $\Gamma(T,h^*M)$. Write $E^\vee=\mathcal Hom_{\mathcal O_S}(E,\mathcal O_S)$; the sheaf $W(E^\vee)$ is represented by the vector group $\operatorname{Spec}_S(\operatorname{Sym}_{\mathcal O_S} E)$. A universal vector extension of $A$ is a commutative $S$-group scheme $A^\natural$ in an exact sequence of abelian sheaves for the faithfully flat, locally finitely presented topology:

$$0\longrightarrow W(E^\vee)\longrightarrow A^\natural\xrightarrow{\pi} A\longrightarrow 0.$$

The defining property is that, for every $M$ as above, pushout along the linear map $W(E^\vee)\to W(M)$ associated to a module map $E^\vee\to M$ gives a bijection from such module maps to equivalence classes of extensions of $A$ by $W(M)$ in abelian fppf sheaves. Equivalence means an isomorphism inducing the identity on both the kernel and the quotient.

In §2.2, Fonseca–Matthes print the universal property as $\operatorname{Hom}_{\mathcal O_S}(E,M)\cong\operatorname{Ext}^1_{S_{\mathrm{fppf}}}(A,V(M))$, with $V$ their vector-group notation and $\operatorname{Ext}^1$ denoting extension classes. With the convention $V(E)=\operatorname{Spec}_S(\operatorname{Sym}_{\mathcal O_S} E)$ in Example 3.1, the kernel is $W(E^\vee)$, so the module map for pushout to $W(M)$ has source $E^\vee$, as in the formulation above.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)

## Proof depends on

None.

## Sources

- T. J. Fonseca and N. Matthes, "A note on the Gauss–Manin connection for abelian schemes", Rendiconti del Seminario Matematico della Università di Padova (2022), doi:10.4171/rsmup/149, arXiv:2201.06402v2, §2.2, equation (2.1) and its universal property, p. 2; Example 3.1 for the symmetric-algebra convention, p. 7.
