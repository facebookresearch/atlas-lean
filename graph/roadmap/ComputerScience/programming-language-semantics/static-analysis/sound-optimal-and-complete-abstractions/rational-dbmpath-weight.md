# Rational DBMPath Weight

For an $n \times n$ matrix $m$ with entries in $\mathbb{Q} \cup \{+\infty\}$ (`WithTop ℚ`) and a
list $p = [p_0, \dots, p_r]$ of indices, the weight is the sum $\sum_{t < r} m_{p_t p_{t+1}}$ of the
consecutive entries, namely `(p.zipWith m p.tail).sum`. It is $0$ for empty and singleton lists, and
$+\infty$ if any consecutive entry is $+\infty$.
