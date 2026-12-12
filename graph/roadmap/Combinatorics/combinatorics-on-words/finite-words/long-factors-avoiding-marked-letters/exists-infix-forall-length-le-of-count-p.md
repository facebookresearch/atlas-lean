# A long factor avoiding at most $k$ marked letters

Let $w$ be a word over $\alpha$, let
$p : \alpha \to \mathrm{Bool}$ mark the letters $a$ with $p(a) = \mathrm{false}$, and let $k$ be a
natural number such that $w$ has at most $k$ marked letters. Then $w$ has a factor $u$ containing
no marked letter with $|w| \le k + (k + 1)\,|u|$, that is,
$|u| \ge \lceil (|w| - k)/(k + 1) \rceil$.

## Sources

- B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15
