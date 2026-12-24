# Decomposition of a proper prefix of an iterated image

Let $\eta : A \to A^*$ be any
morphism on an alphabet $A$ (possibly erasing), let $\ell \ge 1$ and $a \in A$, and let $m$ be a
proper prefix of $\eta^\ell(a)$, that is, a prefix of strictly smaller length. Then there are
words $m'$ and $m''$ over $A$ and a letter $a' \in A$ such that $m'a'$ is a prefix of $\eta(a)$,
$m''$ is a proper prefix of $\eta^{\ell-1}(a')$, and $m = \eta^{\ell-1}(m')\,m''$.

## Sources

- Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24 (2024), Article A112, Lemma 3.5 (Dumont and Thomas, Lemma 1.4). The source assumes $\eta$ is a substitution (nonerasing); the general morphism case is derived here.
