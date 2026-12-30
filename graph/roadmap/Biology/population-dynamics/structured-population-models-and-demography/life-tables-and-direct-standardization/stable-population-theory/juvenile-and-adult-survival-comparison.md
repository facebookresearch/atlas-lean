# Charnov–Schaffer comparison with juvenile and adult survival

Use a yearly census just before breeding. An annual breeds once at age one, producing a mean
of $B$ offspring, then dies. A perennial breeds every year from age one until death, producing
a mean of $b$ offspring each time. Let $B,b$ be positive real numbers. For both life histories
a fraction $c \in (0,1]$ of offspring reaches age one. A fraction $p \in [0,1]$ of each class
of perennial breeders survives to breed the next year, with no upper age limit.

The annual update sends a real breeder count $A \ge 0$ to $cBA$. The perennial update $T$ on a
nonnegative, summable real profile $v$ of breeder counts by integer age is

$$
(Tv)_1 = cb\sum_{x=1}^{\infty} v_x, \qquad (Tv)_{x+1} = p v_x \quad (x \ge 1).
$$

As in the [model with full survival](annual-and-perennial-breeding-profiles.md), a growth
factor is a nonnegative real multiplier of a nonnegative profile of total mass one under the
update. The annual and perennial each have a unique growth factor, respectively
$\lambda_A=cB$ and $\lambda_P=cb+p$. Their intrinsic rates, the natural logarithms of these
factors, satisfy

$$
\log \lambda_A = \log \lambda_P \quad\Longleftrightarrow\quad B=b+\frac{p}{c}.
$$

## Depends on

- [Breeding-age profiles of annuals and immortal perennials](annual-and-perennial-breeding-profiles.md)

## Proof depends on

- [Growth factor of the immortal perennial](../../life-tables/perennial-has-sum-iff.md)
- [Cole's paradox](../../life-tables/log-annual-eq-log-perennial-iff.md)

## Sources

- The growth factors and matching condition are derived here. The [life-history credits](README.md#life-history-credits) concern only the survival conventions.
