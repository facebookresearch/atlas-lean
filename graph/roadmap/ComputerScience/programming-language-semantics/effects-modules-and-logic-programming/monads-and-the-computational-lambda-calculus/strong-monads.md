# Strong monads

A *strong monad* over a category $\mathcal{C}$ with chosen finite products is a monad $(T, \eta, \mu)$ together with a natural transformation
$t_{A,B} : A \times TB \to T(A \times B)$, the *tensorial strength*, such that

- $t_{1,A} ; T(r_A) = r_{TA}$, where $r_A : 1 \times A \to A$ is the canonical isomorphism;
- $t_{A \times B, C} ; T(\alpha_{A,B,C}) = \alpha_{A,B,TC} ; (\mathrm{id}_A \times t_{B,C}) ; t_{A, B \times C}$, where $\alpha$ is the associativity isomorphism;
- $(\mathrm{id}_A \times \eta_B) ; t_{A,B} = \eta_{A \times B}$;
- $(\mathrm{id}_A \times \mu_B) ; t_{A,B} = t_{A, TB} ; T(t_{A,B}) ; \mu_{A \times B}$.

## Remarks

The source's claims beyond the statement above. Moggi, Remark 3.1 (the interpretation of `let` in context), defines $g$ as $\langle\mathrm{id}_c,g_1\rangle;t_{c,c_1};g_2^*$. In Example 3.5 he goes back over the monads of Example 1.4 and shows that each has a tensorial strength.

## Sources

- E. Moggi, "Notions of computation and monads", *Information and Computation* 93(1):55–92, 1991, <https://doi.org/10.1016/0890-5401(91)90052-4>: Section 3, Remark 3.1, Definition 3.2, Remark 3.3 and Example 3.5.
