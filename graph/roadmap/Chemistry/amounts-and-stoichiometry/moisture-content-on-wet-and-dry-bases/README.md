# Moisture content on wet and dry bases

A wet solid with water mass $m_w \ge 0$ and dry-solid mass $m_s > 0$ has the wet-basis moisture
content $w = m_w / (m_w + m_s)$, in $[0, 1)$, and the dry-basis moisture content
$X = m_w / m_s \ge 0$, the [gravimetric water content](../../../EarthScience/hydrology-and-surface-processes/part-02/soil-phase-relations/gravimetric-water-content.md) of soil mechanics. They determine each other through $X = w / (1 - w)$ and $w = X / (1 + X)$,
and $w / (1 - w)$ tends to $+\infty$ as $w \to 1^-$. The definitions take all real inputs, with the
convention $x / 0 = 0$.

- [Wet-basis moisture content $m_w / (m_w + m_s)$](wet-basis.md)
- [Dry basis as a function of the wet basis, $w / (1 - w)$](dry-of-wet.md)
- [Wet basis as a function of the dry basis, $X / (1 + X)$](wet-of-dry.md)
- [For $m_w \ge 0$ and $m_s > 0$, the wet-basis content is nonnegative](wet-basis-nonneg.md)
- [For $m_w \ge 0$ and $m_s > 0$, the wet-basis content is below $1$](wet-basis-lt-one.md)
- [For $m_w \ge 0$ and $m_s > 0$, the dry-basis content is nonnegative](dry-basis-nonneg.md)
- [For $m_s > 0$ and $m_w \ge 0$, $X = w/(1-w)$](dry-basis-of-wet-basis.md)
- [For $m_s > 0$ and $m_w \ge 0$, $w = X/(1+X)$](wet-basis-dry-basis-inv.md)
- [For $w < 1$, converting from wet to dry basis and back returns $w$](wet-of-dry-dry-of-wet.md)
- [For $X \ge 0$, converting from dry to wet basis and back returns $X$](dry-of-wet-wet-of-dry.md)
- [The dry basis $w / (1 - w)$ is unbounded above on $0 \le w < 1$](dry-of-wet-unbounded.md)
- [The dry basis $w / (1 - w)$ tends to $+\infty$ as $w \to 1^-$](tendsto-dry-of-wet-at-one.md)
- [With no dry solids and positive water mass, the wet basis is $1$](wet-basis-eq-one-of-zero-solids.md)
