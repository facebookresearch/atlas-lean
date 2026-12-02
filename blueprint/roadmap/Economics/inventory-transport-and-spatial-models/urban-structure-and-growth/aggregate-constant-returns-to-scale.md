# Aggregate constant returns to scale in the Rossi-Hansberg–Wright model

In the [Rossi-Hansberg–Wright urban growth model](urban-growth-model.md), fix an industry $j$ and a date $t$ and drop both indices. Let the industry have physical capital $K > 0$, human capital $H > 0$, workers $N > 0$ who each work a fraction $u \in (0, 1]$ of their time, and productivity shock $A > 0$, and let it be organized in $\mu > 0$ identical cities, each with capital $K/\mu$, human capital $H/\mu$ and $N/\mu$ workers. Write $s = \gamma + \epsilon$ for the sum of the external-effect elasticities, and assume $0 < s < 1/2$.

**Theorem.**

1. Industry output is $Y(\mu) = Y_0\,\mu^{-s}$ with $Y_0 = AK^{\beta}H^{\alpha+\gamma}N^{1-\alpha-\beta+\epsilon}$ $u^{1-\alpha-\beta}$, and total commuting costs are $bN^{3/2}\mu^{-1/2}$.
2. Output net of commuting costs, $Y(\mu) - bN^{3/2}\mu^{-1/2}$, has exactly one maximizer $\mu^* > 0$. It satisfies

    $$\mu^* = \Bigl[\frac{2s}{b}\frac{Y}{N}\Bigr]^{-2}N, \qquad bN^{3/2}(\mu^*)^{-1/2} = 2sY, \qquad Y = Y(\mu^*),$$

    so total commuting costs at the optimal number of cities are a share $2s$ of output.

3. At $\mu^*$, net output is

    $$\hat Y = F\hat A\,H^{\hat\alpha}K^{\hat\beta}N^{1-\hat\alpha-\hat\beta}u^{\hat\phi}, \qquad F = (1 - 2s)\Bigl[\frac{2s}{b}\Bigr]^{2s/(1-2s)},$$

    with $\hat A = A^{1/(1-2s)}$, $\hat\alpha = (\alpha + \gamma)/(1 - 2s)$, $\hat\beta = \beta/(1 - 2s)$ and $\hat\phi = (1 - \alpha - \beta)/(1 - 2s)$, and output is $Y = \hat Y/(1 - 2s)$.

4. Consequently, for fixed $A$ and $u$, both industry output $Y$ and net output $\hat Y$ at the optimal number of cities are homogeneous of degree one in $(K, H, N)$.

**Proof.** (1) A city with capital $k = K/\mu$, human capital $h = H/\mu$ and $n = N/\mu$ workers has total human capital $H/\mu$ and $N/\mu$ workers, so it produces

$$A(H/\mu)^{\gamma}(N/\mu)^{\epsilon}(K/\mu)^{\beta}(H/\mu)^{\alpha}(uN/\mu)^{1-\alpha-\beta},$$

and $\mu$ such cities produce

$$Y_0\mu^{1-\gamma-\epsilon-\beta-\alpha-(1-\alpha-\beta)} = Y_0\mu^{-s}.$$

Each city's commuting costs are $b(N/\mu)^{3/2}$, a total of $bN^{3/2}\mu^{-1/2}$.

(2) Let $f(\mu) = Y_0\mu^{-s} - c\mu^{-1/2}$ with $c = bN^{3/2} > 0$. Then $f'(\mu) = \mu^{-3/2}\bigl[c/2 - sY_0\mu^{1/2-s}\bigr]$. Since $1/2 - s > 0$ and $sY_0 > 0$, the bracket decreases strictly and continuously from $c/2 > 0$ (as $\mu \to 0$) to $-\infty$, so it has exactly one zero $\mu^*$, with $f' > 0$ before it and $f' < 0$ after it; hence $\mu^*$ is the unique maximizer. The condition $f'(\mu^*) = 0$ reads $\tfrac{c}{2}(\mu^*)^{-1/2} = sY_0(\mu^*)^{-s} = sY$, that is $bN^{3/2}(\mu^*)^{-1/2} = 2sY$; squaring $(\mu^*)^{1/2} = bN^{3/2}/(2sY)$ gives $\mu^* = b^2N^3/(4s^2Y^2) = [2sY/(bN)]^{-2}N$.

(3) From $(\mu^*)^{1/2-s} = c/(2sY_0)$, $(\mu^*)^{-s} = \bigl(2sY_0/(bN^{3/2})\bigr)^{2s/(1-2s)}$, so

$$Y = Y_0(\mu^*)^{-s} = \Bigl(\frac{2s}{b}\Bigr)^{2s/(1-2s)}Y_0^{1/(1-2s)}N^{-3s/(1-2s)}, \qquad \hat Y = Y - 2sY = (1 - 2s)Y.$$

Expanding $Y_0^{1/(1-2s)}$ gives

$$\hat AK^{\hat\beta}H^{\hat\alpha}u^{\hat\phi}N^{(1-\alpha-\beta+\epsilon-3s)/(1-2s)},$$

and the exponent of $N$ is

$$(1 - \alpha - \beta - 3\gamma - 2\epsilon)/(1 - 2s) = 1 - \hat\alpha - \hat\beta,$$

because

$$(1 - 2\gamma - 2\epsilon) - (\alpha + \gamma) - \beta = 1 - \alpha - \beta - 3\gamma - 2\epsilon.$$

(4) The exponents of $H$, $K$ and $N$ in $\hat Y$ sum to $\hat\alpha + \hat\beta + (1 - \hat\alpha - \hat\beta) = 1$, so $\hat Y$ is homogeneous of degree one in $(K, H, N)$, and so is $Y = \hat Y/(1 - 2s)$.

## Depends on

- [Rossi-Hansberg–Wright urban growth model](urban-growth-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- E. Rossi-Hansberg and M. L. J. Wright, "Urban structure and growth", *Review of Economic Studies* 74(2):597–624, 2007, <https://doi.org/10.1111/j.1467-937X.2007.00432.x>: Section 2.6 (efficient allocations: the planner's resource constraint (6)) and Section 3.1 (the resource constraint in industry aggregates, the optimal number of cities (10), total commuting costs (11), the condition $\gamma_j + \epsilon_j < 1/2$, net output (12) with $F_j$, $\hat A_{tj}$, $\hat\alpha_j$, $\hat\beta_j$, $\hat\phi_j$, and Proposition 2). The source derives Proposition 2 from (10)–(12) in the text; the page proves the uniqueness of the optimal number of cities and the closed forms. (Read in the published version.)
