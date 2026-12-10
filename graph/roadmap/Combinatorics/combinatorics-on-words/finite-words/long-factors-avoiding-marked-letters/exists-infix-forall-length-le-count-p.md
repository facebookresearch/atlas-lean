# A long factor avoiding marked letters

Let $w$ be a word over $\alpha$ and let
$p : \alpha \to \mathrm{Bool}$ mark the letters $a$ with $p(a) = \mathrm{false}$; let $e$ be the
number of marked letters of $w$. Then $w$ has a factor (a block of consecutive letters) $u$
containing no marked letter with $|w| \le e + (e + 1)\,|u|$: the $e$ marked letters cut $w$ into
at most $e + 1$ blocks of unmarked letters, and one of them has at least $(|w| - e)/(e + 1)$
letters.

## Sources

- B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Definition and existence of ε-cores", proof of Lemma 1, https://doi.org/10.1186/1471-2105-12-S9-S15
