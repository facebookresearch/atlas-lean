# Dominant AND

For a dominant input $i_0$ among $n$ inputs (`i₀ : Fin n`) and binary inputs
$X = (X_i)_{i < n}$ (`X : Fin n → Bool`), `dominantAnd i₀ X` is true if and only if $X_{i_0}$ is
true and $X_j$ is true for some $j \ne i_0$.

## Sources

- introduced here, for the dominant AND $f_n(X) = X_1 \wedge (X_2 \vee \dots \vee X_n)$ of R. D. Cazé, M. Stimberg, F1000Research 9 (2020) 1174, equation (5) (version 3, the version read), which is stated there with the dominant input $X_1$.
