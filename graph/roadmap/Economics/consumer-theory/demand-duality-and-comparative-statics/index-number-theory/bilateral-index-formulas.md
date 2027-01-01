# Bilateral index number formulas

A bilateral index compares prices or quantities of two situations from the observed price and quantity vectors alone. This page fixes the Laspeyres, Paasche, Fisher, Törnqvist and Sato–Vartia formulas and the expenditure-share notation used throughout index number theory.

**Setting.** Fix $N\ge 1$ goods and two situations $t\in\{0,1\}$ with prices $p^t\in\mathbb{R}^N_{++}$ and quantities $q^t\in\mathbb{R}^N_+\setminus\{0\}$, so every value $p^s\cdot q^t$ is strictly positive. The expenditure shares are

$$
s_n^t=\frac{p_n^t q_n^t}{p^t\cdot q^t},\qquad n=1,\dots,N,\qquad \sum_{n=1}^N s_n^t=1 .
$$

**Definition (bilateral price indexes).** The [Laspeyres](../../../national-accounts-money-and-prices/fisher-price-index/laspeyres.md), [Paasche](../../../national-accounts-money-and-prices/fisher-price-index/paasche.md) and [Fisher](../../../national-accounts-money-and-prices/fisher-price-index/fisher-index.md) price indexes are those of the linked pages, in the notation used here

$$
P_L=\frac{p^1\cdot q^0}{p^0\cdot q^0},\qquad P_P=\frac{p^1\cdot q^1}{p^0\cdot q^1},\qquad P_F=\sqrt{P_L P_P}.
$$

The Törnqvist price index is

$$
\ln P_T=\sum_{n=1}^N \tfrac12\left(s_n^0+s_n^1\right)\ln\frac{p_n^1}{p_n^0}.
$$

When $q^0,q^1\in\mathbb{R}^N_{++}$, let $L(a,b)=(a-b)/(\ln a-\ln b)$ for distinct $a,b>0$ and $L(a,a)=a$. The Sato–Vartia price index is

$$
\ln P_{SV}=\sum_{n=1}^N \frac{L(s_n^0,s_n^1)}{\sum_{m=1}^N L(s_m^0,s_m^1)}\ln\frac{p_n^1}{p_n^0}.
$$

**Definition (bilateral quantity indexes).** Obtain $Q_L,Q_P,Q_F$ by exchanging the roles of $p$ and $q$; for instance $Q_L=p^0\cdot q^1/p^0\cdot q^0$ and $Q_P=p^1\cdot q^1/p^1\cdot q^0$. Define $Q_T,Q_{SV}$ by the same exchange only when both $q^0$ and $q^1$ are componentwise strictly positive. The Fisher pair satisfies the product test $P_FQ_F=p^1\cdot q^1/p^0\cdot q^0$.

## Depends on

- [Laspeyres price index](../../../national-accounts-money-and-prices/fisher-price-index/laspeyres.md)
- [Paasche price index](../../../national-accounts-money-and-prices/fisher-price-index/paasche.md)
- [Fisher index as the geometric mean of Laspeyres and Paasche](../../../national-accounts-money-and-prices/fisher-price-index/fisher-index.md)

## Proof depends on

None.

## Sources

- [Konüs (1939), The Problem of the True Index of the Cost of Living, Econometrica 7, 10–29](https://doi.org/10.2307/1906997)
- [Diewert (1976), Exact and superlative index numbers, Journal of Econometrics 4, 115–145](https://doi.org/10.1016/0304-4076(76)90009-9)
