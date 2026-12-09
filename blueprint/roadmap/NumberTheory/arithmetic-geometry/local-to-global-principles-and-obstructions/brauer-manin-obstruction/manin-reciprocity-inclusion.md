# Global reciprocity and the Brauer–Manin inclusion

For every proper variety $X$ over a number field $K$, the diagonal image of $X(K)$ and its adelic closure $\overline{X(K)}$ are contained in the Brauer–Manin set $X(\mathbb{A}_K)^{\operatorname{Br}} \subseteq X(\mathbb{A}_K)$, giving a cohomological obstruction to both the Hasse principle and weak approximation.

**Theorem (Manin, 1971, ICM 1970).** Let $K$ be a number field and let $X$ be a proper $K$-variety. Under the diagonal embedding $X(K) \hookrightarrow X(\mathbb{A}_K)$,

$$
X(K) \subseteq \overline{X(K)} \subseteq X(\mathbb{A}_K)^{\operatorname{Br}} \subseteq X(\mathbb{A}_K)^{\operatorname{Br}_1} \subseteq X(\mathbb{A}_K),
$$

where $\overline{X(K)}$ denotes the closure of $X(K)$ in $X(\mathbb{A}_K)$. Consequently:

1. (**Brauer–Manin obstruction to the Hasse principle**) If $X(\mathbb{A}_K) \ne \emptyset$ and $X(\mathbb{A}_K)^{\operatorname{Br}} = \emptyset$, then $X(K) = \emptyset$;
2. (**Brauer–Manin obstruction to weak approximation**) If $X(\mathbb{A}_K)^{\operatorname{Br}} \subsetneq X(\mathbb{A}_K)$, then $X(K)$ is not dense in $X(\mathbb{A}_K)$ (weak approximation fails for $X$).

## Proof sketch

Let $P \in X(K)$ be a global rational point and $\mathcal{A} \in \operatorname{Br}(X)$. Pulling back $\mathcal{A}$ along $P \colon \operatorname{Spec} K \to X$ gives a global class $\alpha = P^*(\mathcal{A}) \in \operatorname{Br}(K)$ whose localization at every place $v$ is $\alpha_v = \mathcal{A}(P_v)$. By the Brauer–Hasse–Noether global reciprocity law, $\sum_v \operatorname{inv}_v(\mathcal{A}(P_v)) = \sum_v \operatorname{inv}_v(\alpha_v) = 0$ in $\mathbb{Q}/\mathbb{Z}$, so $P \in X(\mathbb{A}_K)^{\operatorname{Br}}$. Because each evaluation map $(P_v) \mapsto \langle (P_v), \mathcal{A} \rangle_{\mathrm{BM}}$ is continuous into the discrete group $\mathbb{Q}/\mathbb{Z}$, $X(\mathbb{A}_K)^{\operatorname{Br}}$ is closed in $X(\mathbb{A}_K)$ and therefore contains $\overline{X(K)}$.

## Depends on

- [Manin's Brauer–Manin pairing and Brauer–Manin set](brauer-manin-pairing.md)
- [Brauer–Hasse–Noether exact sequence](../hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md)

## Proof depends on

- [Manin's Brauer–Manin pairing and Brauer–Manin set](brauer-manin-pairing.md)
- [Brauer–Hasse–Noether exact sequence](../hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md)

## Sources

- Yuri I. Manin, *Le groupe de Brauer–Grothendieck en géométrie diophantienne*, in *Actes du Congrès International des Mathématiciens (Nice, 1970)*, Tome 1, Gauthier-Villars, 1971, 401–411, <https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1970.1/ICM1970.1.ocr.pdf>.
- Bjorn Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics 186, American Mathematical Society, 2017, §8.2, <https://doi.org/10.1090/gsm/186>.
