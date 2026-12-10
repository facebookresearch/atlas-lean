# $U_q$ as the set of traces of the norm-one elements of $\mathbb{F}_{q^2}$ outside $\mathbb{F}_q$

**$U_q$ as the set of traces of the norm-one elements of $\mathbb{F}_{q^2}$ outside
$\mathbb{F}_q$.** Let $K$ be a finite field and let $L$ be a field extension of $K$ of degree $2$.
Then the set $U_K$ of $s \in K$ with $x^2 - sx + 1$ irreducible in $K[x]$ is the set of traces
$\operatorname{Tr}_{L/K}(\beta)$ of the elements $\beta \in L$ that are not in $K$ and have norm
$N_{L/K}(\beta) = 1$.

With $q = \# K$, the trace and the norm are $\operatorname{Tr}_{L/K}(\beta) = \beta + \beta^q$ and
$N_{L/K}(\beta) = \beta^{q+1}$ (`FiniteField.algebraMap_trace_eq_sum_pow`,
`FiniteField.algebraMap_norm_eq_pow`), the forms the source uses. The proof: if $\beta \notin K$
has norm $1$ and trace $s$, the roots of $x^2 - sx + 1$ in $L$ are $\beta$ and
$\beta^q = s - \beta$, neither in $K$. Conversely, if $x^2 - sx + 1$ is irreducible, then
$K[x]/(x^2 - sx + 1)$ is a field of degree $2$ over $K$, so it embeds in $L$
(`FiniteField.nonempty_algHom_of_finrank_dvd`) and gives a root $\beta \in L \setminus K$. As
$\beta$ is also a root of $x^2 - \operatorname{Tr}(\beta)\, x + N(\beta)$, comparing the two
equations gives $\operatorname{Tr}(\beta) = s$ and $N(\beta) = 1$.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, first sentence, p. 3 of the author's version with the corrections of April 15, 2019: "We have $U_q = \operatorname{Tr}(\{\beta \in \mathbb{F}_{q^2} - \mathbb{F}_q : N(\beta) = 1\})$, where $\operatorname{Tr}$ and $N$ are the trace and norm for $\mathbb{F}_{q^2}/\mathbb{F}_q$."
