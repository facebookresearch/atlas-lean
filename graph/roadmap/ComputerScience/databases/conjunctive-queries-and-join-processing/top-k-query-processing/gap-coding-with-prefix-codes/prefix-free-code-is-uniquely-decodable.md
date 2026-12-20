# A prefix-free set of nonempty codewords is uniquely decodable

Let $\Sigma$ be a type (an alphabet, possibly empty or infinite) and let $S \subseteq \Sigma^*$ be a set of finite words over $\Sigma$ that does not contain the empty word $\varepsilon$ and is prefix-free: for all $x, y \in S$, if $x$ is a prefix of $y$, then $x = y$. Then $S$ is uniquely decodable: for any two finite lists $L_1 = (w_1, \dots, w_r)$ and $L_2 = (v_1, \dots, v_s)$ ($r, s \ge 0$, empty lists included) of words in $S$, if their concatenations $w_1 \cdots w_r$ and $v_1 \cdots v_s$ are equal in $\Sigma^*$, then $L_1 = L_2$.

## Sources

- Mathlib, module `Mathlib.InformationTheory.Coding.PrefixFree`, theorem `InformationTheory.IsPrefixFree.isUniquelyDecodable`, at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/Coding/PrefixFree.lean>).
