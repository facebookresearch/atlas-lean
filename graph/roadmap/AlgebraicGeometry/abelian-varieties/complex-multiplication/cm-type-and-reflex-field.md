# CM field, CM type, and reflex field

A CM field $K$ is a totally imaginary quadratic extension of a totally real number field $K_0$; a CM type $\Phi$ selects one complex embedding from each conjugate pair, determining the reflex field $K^r$ and reflex CM type $\Phi^r$.

A number field $K$ of degree $2g$ over $\mathbb{Q}$ is a **CM field** if it is a totally imaginary quadratic extension of a totally real subfield $K_0$ of degree $g$. Complex conjugation $\rho$ defines a canonical nontrivial automorphism of $K/K_0$ that is independent of the choice of complex embedding $K \hookrightarrow \mathbb{C}$.

A **CM type** of $K$ is a subset $\Phi \subset \operatorname{Hom}(K, \mathbb{C})$ of size $g$ such that $\Phi \sqcup \rho\Phi = \operatorname{Hom}(K, \mathbb{C})$. A CM type $(K, \Phi)$ is **primitive** if it is not induced from a CM type $(K', \Phi')$ of any proper CM subfield $K' \subsetneq K$ (equivalently, the associated complex abelian variety $\mathbb{C}^g / \Phi(\mathfrak{a})$ is simple).

Let $L/\mathbb{Q}$ be the Galois closure of $K$ inside $\mathbb{C}$, let $\Phi_L = \{\sigma \in \operatorname{Gal}(L/\mathbb{Q}) : \sigma|_K \in \Phi\}$, and set $\Phi_L^{-1} = \{\sigma^{-1} : \sigma \in \Phi_L\}$. The **reflex field** of $(K, \Phi)$ is the subfield

$$
K^r = \mathbb{Q}\!\left(\sum_{\varphi \in \Phi} \varphi(x) : x \in K\right) = L^{H}, \qquad H = \{\tau \in \operatorname{Gal}(L/\mathbb{Q}) : \tau \Phi_L = \Phi_L\},
$$

and the **reflex CM type** $\Phi^r$ is the set of restrictions of $\Phi_L^{-1}$ to $K^r$. The pair $(K^r, \Phi^r)$ is a primitive CM type of degree dividing $2^g g!$.

## Depends on

- [Potential good reduction of abelian varieties with complex multiplication](good-reduction-of-cm-abelian-varieties.md)

## Proof depends on

None.

## Sources

- G. Shimura, *Abelian Varieties with Complex Multiplication and Modular Functions*, Princeton Mathematical Series 46, Princeton University Press, 1998, [doi:10.1515/9781400883943](https://doi.org/10.1515/9781400883943), Chapter II, Section 8.
- S. Lang, *Complex Multiplication*, Grundlehren der mathematischen Wissenschaften 255, Springer, 1983, [doi:10.1007/978-1-4612-5485-0](https://doi.org/10.1007/978-1-4612-5485-0), Chapter 1, Section 5.
