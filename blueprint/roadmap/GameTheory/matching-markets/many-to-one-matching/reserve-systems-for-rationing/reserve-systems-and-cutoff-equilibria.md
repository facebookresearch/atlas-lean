# Reserve systems and cutoff equilibria

A *reserve system* has a finite set $I$ of individuals, $q$ identical units, and a finite set $C$ of categories, with $r_c$ units reserved for category $c$ and $\sum_{c \in C} r_c = q$. Each category $c$ has a linear order $\pi_c$ on $I \cup \{\varnothing\}$, its priority order. Write $x \succ_c y$ when $x$ is above $y$ in $\pi_c$, and $x \succeq_c y$ when $x = y$ or $x \succ_c y$. Individual $i$ is *eligible* for $c$ if $i \succ_c \varnothing$.

A *matching* is a function $\mu : I \to C \cup \{\varnothing\}$ with $|\mu^{-1}(c)| \le r_c$ for every $c \in C$; $\mu(i) = c$ means that $i$ receives a unit through category $c$, and $\mu(i) = \varnothing$ that $i$ receives none. A matching $\mu$

- *complies with eligibility requirements* if $\mu(i) = c$ implies $i \succ_c \varnothing$;
- is *non-wasteful* if $i \succ_c \varnothing$ and $\mu(i) = \varnothing$ imply $|\mu^{-1}(c)| = r_c$;
- *respects priorities* if $\mu(i) = c$ and $\mu(i') = \varnothing$ imply $i \succ_c i'$,

for all $i, i' \in I$ and $c \in C$.

A *cutoff* for category $c$ is an element $f_c \in I \cup \{\varnothing\}$ with $f_c \succeq_c \varnothing$, and a *cutoff vector* is a list $f = (f_c)_{c \in C}$ of cutoffs. At $f$, the *budget set* of individual $i$ is $B_i(f) = \{c \in C : i \succeq_c f_c\}$. A *cutoff equilibrium* is a pair $(f, \mu)$ of a cutoff vector and a matching such that

1. for every $i \in I$, $\mu(i) \in B_i(f) \cup \{\varnothing\}$, and $\mu(i) \in B_i(f)$ whenever $B_i(f) \ne \varnothing$;
2. for every $c \in C$, $|\mu^{-1}(c)| < r_c$ implies $f_c = \varnothing$.

The first condition is choice within the budget set, and the second, market clearing.

## Expansion

Statement prerequisites:

None: the model uses only finite sets and linear orders.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Parag A. Pathak, Tayfun Sönmez, M. Utku Ünver and M. Bumin Yenmez, "Fair allocation of vaccines, ventilators and antiviral treatments: Leaving no ethical value behind in health care rationing", Management Science (2024), Sections 3.1–3.4, Definitions 1–3 and the definition of a cutoff equilibrium; read in the authors' arXiv version (arXiv:2008.00374v3, marked forthcoming in Management Science), as numbered there. <https://doi.org/10.1287/mnsc.2022.00930>
