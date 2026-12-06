# Term substitution depends only on the values of the substitution

Let $L$ be a
first-order language, let $s$ be a term of $L$ with variables in a type $\beta$, and let $g$ and
$g'$ assign to each variable in $\beta$ a term of $L$ with variables in a type $\gamma$. If
$g(a) = g'(a)$ for every $a \in \beta$, then substituting $g$ into $s$ gives the same term as
substituting $g'$ into $s$.

The formal statement takes $\beta$ and $\gamma$ in one common universe.

## Sources

- [`Cslib.Logic.FOL.subst_congr`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L408-L416), the exact formal statement and proof.
