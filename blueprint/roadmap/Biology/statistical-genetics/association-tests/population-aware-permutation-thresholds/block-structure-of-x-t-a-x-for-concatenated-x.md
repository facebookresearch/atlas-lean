# Block structure of X^T A X for concatenated X

This page is about the matrix $X^{\top}AX$ in the least-squares estimates of a linear mixed model. Here the fixed-effects matrix $X$ is a covariate block $Z$ with one SNP column $s$ added. The page asks how this matrix splits into parts that depend on the SNP and parts that do not.

**Setting.** Let $n$ be the number of individuals and $c$ the number of fixed effects. Let $Z\in\mathbb{R}^{n\times(c-1)}$ be an arbitrary matrix, for example the column of ones for the intercept and the covariates. Let $s\in\mathbb{R}^n$ be a vector, for example the SNP under test. Let $A\in\mathbb{R}^{n\times n}$ be a symmetric matrix. $X = [Z, s]\in\mathbb{R}^{n\times c}$ is the matrix that we get when we add $s$ to $Z$ as the last column.

**Lemma.** The covariate block is shared by all SNPs, since for $X = [Z, s]$ and symmetric $A$, the matrix $X^{\top}AX\in\mathbb{R}^{c\times c}$ has the block structure

$$X^{\top}AX = \begin{pmatrix} Z^{\top}AZ & Z^{\top}As\\ (Z^{\top}As)^{\top} & s^{\top}As\end{pmatrix},$$

and its block $Z^{\top}AZ$ does not depend on $s$.

## Depends on

None.

## Proof depends on

None.

## Expansion

In population-aware permutations, $Z^{\top}AZ$ is computed once per permutation and only the SNP-dependent blocks are computed in batches. The block decomposition makes population-aware permutations about as fast as phenotype-only permutations.

## Sources

- John M, Korte A, Todesco M, Grimm DG. Population-aware permutation-based significance thresholds for genome-wide association studies. *Bioinformatics Advances* 4(1):vbae168 (2024), Section 2.3.3, Lemma 2. <https://doi.org/10.1093/bioadv/vbae168>. PMCID: PMC11639184.
