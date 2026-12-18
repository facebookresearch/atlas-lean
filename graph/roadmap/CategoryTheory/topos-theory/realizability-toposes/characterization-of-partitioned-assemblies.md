# Categories of partitioned assemblies are the w.l.c.c. well-pointed local categories with a discrete generic object

Frey characterized categories of partitioned assemblies over partial combinatory algebras up to equivalence, by intrinsic categorical properties.

**PCAs in Frey's sense.** A *partial applicative structure* is a set $A$ with a partial binary operation $(a, b) \mapsto a \cdot b$; a *polynomial* over $A$ is a term built from variables, constants in $A$ and application. Write $s \preceq t$ for: if $s$ is defined then $t$ is defined and $s = t$. A *PCA* is a partial applicative structure such that for every polynomial $t[x_1, \dots, x_{n+1}]$ there is $e \in A$ with $e \cdot a_1 \cdots a_n$ defined and $t[a_1, \dots, a_{n+1}] \preceq e \cdot a_1 \cdots a_{n+1}$ for all $a_1, \dots, a_{n+1} \in A$. This is more general than the classical notion, which requires Kleene equality in place of $\preceq$. Partitioned assemblies over such an $A$ are defined exactly as in [assemblies over a partial combinatory algebra](assemblies-over-a-partial-combinatory-algebra.md).

By a theorem of Faber and van Oosten, every PCA in this sense is isomorphic to a PCA in the classical sense, in the category whose objects are PCAs and whose arrows are applicative morphisms (total relations realized by an element, compared up to a preorder). This is an isomorphism in that category, a pair of applicative morphisms whose composites are equivalent to the identities, and not an identity of applicative structures. Frey notes that this makes the distinction immaterial for the characterization below.

**Local categories.** A *local category* is a locally small category $\mathcal C$ with finite limits whose global-sections functor $\Gamma = \mathcal C(1, -) : \mathcal C \to \mathbf{Set}$ has a right adjoint $\nabla$; it is *well-pointed* if $\Gamma$ is faithful. Let $\eta_C : C \to \nabla \Gamma C$ be the unit. In a local category:

- an arrow $f : B \to A$ is *closed* if the square formed by $f$, $\eta_B$, $\eta_A$ and $\nabla \Gamma f$ is a pullback;
- an object $G$ is *separated* if $\eta_G$ is monic, and *generic* if every object $C$ admits a closed arrow $C \to G$;
- an object $G$ is *discrete* if, for every span $C \xleftarrow{e} D \xrightarrow{f} G$ with $e$ closed and $\Gamma e$ surjective, there is a unique $g : C \to G$ with $g e = f$.

A finite-limit category is *weakly locally cartesian closed* (w.l.c.c.) if for all arrows $b : B \to J$ and $u : J \to I$ the presheaf $(\mathcal C/J)(u^* -, b) : (\mathcal C/I)^{\mathrm{op}} \to \mathbf{Set}$ is weakly representable, that is, covered by a representable presheaf.

**Theorem (Frey).** For a category $\mathcal C$ the following are equivalent:

1. $\mathcal C$ is equivalent to $\mathbf{PAsm}(A)$ for some PCA $A$;
2. $\mathcal C$ is w.l.c.c. and well-pointed local, and has a discrete generic object;
3. $\mathcal C$ is w.l.c.c. and local, and has a separated discrete generic object.

**About the proof.** PCAs correspond to the functionally complete, shallow, cartesian *discrete combinatory objects*: sets with a family of partial endofunctions closed under weak composition. These correspond to well-pointed local categories with a discrete generic object, via the family fibration whose total category is $\mathbf{PAsm}$. Functional completeness of the combinatory object matches weak local cartesian closure of the category. Items 2 and 3 are equivalent because a local category with a generic object is well-pointed exactly when the generic object is separated.

## Depends on

- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)

## Proof depends on

- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)
- [DCOs induced by PCAs are functionally complete](induced-dcos-are-functionally-complete.md)
- [A cartesian shallow functionally complete DCO yields a PCA](functionally-complete-dco-gives-pca.md)

## Expansion

Prove Lemma 3.5, Proposition 3.6 (shallow cartesian DCOs correspond to well-pointed local categories with a discrete generic object) and Proposition 3.7 (functional completeness corresponds to weak local cartesian closure) (Frey, §3).

## Sources

- [J. Frey, *Characterizing partitioned assemblies and realizability toposes*, arXiv:1404.6997v2, 2 August 2018](https://arxiv.org/abs/1404.6997v2): Introduction (p. 1; the remark that the distinction between the general and the traditional notion of PCA is immaterial for the characterizations); Conventions 2.1 and Definition 2.2 (pp. 2–3); Definition 2.7 and the remark after it (pp. 5–6); Definition 3.1 (p. 8); Definition 3.2 (p. 8); Definition 3.3 and Lemma 3.5 (p. 9); Proposition 3.6 and the definition of w.l.c.c. categories (pp. 9–10); Proposition 3.7 (p. 10); Theorem 3.8 and Corollary 3.9 with proofs (p. 12). Published in J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012); numbering and pages were checked in arXiv v2 only.
- E. Faber and J. van Oosten, *Effective operations of type 2 in PCAs*, Computability 5(2) (2016) 127–146, [doi:10.3233/COM-150048](https://doi.org/10.3233/COM-150048); read in [arXiv:1408.4984v1](https://arxiv.org/abs/1408.4984v1) (21 August 2014), whose numbering and pages are cited here: Definition 2.3 (p. 3), Definition 2.6 and the paragraph after it (p. 5; applicative morphisms and the category of PCAs), and Section 5.4, Definition 5.7 and Theorem 5.8 (p. 19; every PCA is isomorphic to a strict PCA).
