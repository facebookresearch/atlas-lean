# The resolvent of a resolvent-positive operator is positive exactly to the right of the spectral bound

Let $A$ be a [resolvent-positive operator](resolvent-positive-operator.md) on an ordered Banach space $X$ whose closed cone is generating and normal, and let $s(A)$ be its spectral bound. Then $s(A)<+\infty$, and:

1. if $s(A)>-\infty$, then $s(A)\in\sigma(A)$;
2. for a real number $\lambda\in\rho(A)$, the operator $(\lambda-A)^{-1}$ is positive if and only if $\lambda>s(A)$;
3. if $s(A)<\lambda\le\mu$, then $0\le(\mu-A)^{-1}\le(\lambda-A)^{-1}$.

If $\sigma(A)$ is empty, then $s(A)=-\infty$ and $(\lambda-A)^{-1}$ is positive for every real $\lambda$.

## Depends on

- [Resolvent-positive operators and their spectral bound](resolvent-positive-operator.md)

## Proof depends on

- [A positive operator has spectral radius below one exactly when $I-T$ has a positive inverse](positive-inverse-criterion-for-spectral-radius-below-one.md)

## Expansion

Find the locators of the definitions in the papers of Arendt and Thieme. The listed prerequisite and the resolvent identity suffice. A formal proof first needs the resolvent of a closed operator that is not everywhere defined, with its spectral mapping $\nu\mapsto1/(\mu-\nu)$.

## Sources

- W. Arendt, Resolvent positive operators, Proceedings of the London Mathematical Society (3) 54 (1987), 321–349 (not read; unverified), for the notion only.
- H. R. Thieme, Spectral bound and reproduction number for infinite-dimensional population structure and time heterogeneity, SIAM Journal on Applied Mathematics 70 (2009), 188–211, <https://doi.org/10.1137/080732870> (not read; unverified), for the notion only.
- The three assertions are derived here.
