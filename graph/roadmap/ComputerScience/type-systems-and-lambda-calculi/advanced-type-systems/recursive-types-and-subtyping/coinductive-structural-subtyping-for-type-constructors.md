# Coinductive structural subtyping for type constructors

A finite signature gives each type constructor $t$ exactly one definition $t[\vec{\alpha}]\triangleq A$. The list $\vec{\alpha}$ consists of distinct formal type parameters and may be empty. The structural body $A$ is closed apart from these parameters and may refer to constructors in the signature, including $t$ itself.

A named type is a constructor application $t[\theta]$, a formal type parameter $\alpha$, or a type variable $x$. The substitution $\theta$ assigns a named type to each formal parameter of $t$. Write $t[\tau_1,\ldots,\tau_n]$ for an application with arguments in the order of the parameter list, and simply $t$ for a nullary application. The type variables $x$ are distinct from formal parameters and are bound by type quantifiers.

A structural type is a product $\tau_1\times\tau_2$, the unit $\mathbf{1}$, a variant record $+\{\ell:\tau_\ell\}_{\ell\in L}$, a record $\mathsf{N}\{\ell:\tau_\ell\}_{\ell\in L}$, a function $\tau_1\to\tau_2$, or a quantified type $\exists x.\tau$ or $\forall x.\tau$. Here each $\tau$ denotes a named type and each $L$ is a finite, possibly empty set of field labels. In particular, field types are named even when their unfoldings are structural types.

**Definition.** For a fixed signature, structural subtyping of named types, $\tau\leq\sigma$, and of structural types, $A\leq B$, is the greatest pair of relations generated jointly by the following rules. Equivalently, a judgment holds if it has a possibly infinite derivation by the rules. The judgments have no free formal parameters; type variables can occur free in premises under quantifiers.

- **Unfolding and variables.** If $t$ and $u$ have bodies $A$ and $B$, respectively, then $t[\theta]\leq u[\phi]$ has premise $\theta(A)\leq\phi(B)$, where $\theta$ and $\phi$ are applied without capture. A type variable is comparable only with itself.
- **Unit, products and functions.** The unit is a subtype of itself. Products compare their two components covariantly. The premises for $\tau_1\to\tau_2\leq\sigma_1\to\sigma_2$ are $\sigma_1\leq\tau_1$ and $\tau_2\leq\sigma_2$.
- **Records.** For $\mathsf{N}\{\ell:\tau_\ell\}_{\ell\in L}\leq\mathsf{N}\{k:\sigma_k\}_{k\in K}$, require $K\subseteq L$ and $\tau_k\leq\sigma_k$ for every $k\in K$.
- **Variant records.** For $+\{\ell:\tau_\ell\}_{\ell\in L}\leq+\{k:\sigma_k\}_{k\in K}$, require $L\subseteq K$ and $\tau_\ell\leq\sigma_\ell$ for every $\ell\in L$.
- **Quantifiers.** Compare a universal type only with a universal type, and an existential type only with an existential type. Rename the two bound variables to the same fresh variable and compare the resulting bodies covariantly.

There are no other rules. In particular, a record and a variant record do not compare directly, and an empty label set is handled by the same width and depth conditions as any other label set.

## Sources

- Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>; [arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.1 for the two syntactic categories and substitutions, and §2.2, Fig. 1, for the coinductive rules.
