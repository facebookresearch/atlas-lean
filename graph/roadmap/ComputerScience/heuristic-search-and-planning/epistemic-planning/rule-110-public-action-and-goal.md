# The public action and search goal for rule 110

Use $Ag=\{a,b\}$, propositions $H,p$ and the abbreviation $\langle x\rangle\theta=\neg K_x\neg\theta$. Write $f_{110}$ for the Boolean function of rule 110, in left, centre, right order. It is false on $000,100,111$ and true on the other five triples. To apply it to formulas, fix its disjunctive normal form

$$
f_{110}(\ell,m,r)=(\neg\ell\land\neg m\land r)\lor(\neg\ell\land m\land\neg r)\lor(\neg\ell\land m\land r)\lor(\ell\land\neg m\land r)\lor(\ell\land m\land\neg r)
$$

and substitute formulas for $\ell,m,r$.

The public action $F_{110}$ has one event, necessarily the actual event, with precondition $\top$. Its postcondition for $H$ is $H$. Its postcondition for $p$ is

$$
\begin{aligned}
&\bigl(H\to f_{110}(\langle b\rangle(\neg H\land p),p,\langle a\rangle(\neg H\land p))\bigr)\\
{}\land{}&\bigl(\neg H\to f_{110}(\langle a\rangle(H\land p),p,\langle b\rangle(H\land p))\bigr).
\end{aligned}
$$

For the goal, put $B_0=\neg p$ and $B_1=p$. Define two tests $E,O$ on binary words, with $E(\varepsilon)=H$ and $O(\varepsilon)=\neg H$ for the empty word. For a bit $d$ followed by a word $u$, set

$$
\begin{aligned}
E(du)&=H\land B_d\land\langle a\rangle O(u),\\
O(du)&=\neg H\land B_d\land\langle b\rangle E(u).
\end{aligned}
$$

The fixed goal is $\Phi_{110}=\hat C_{Ag}(E(h)\lor O(h))$ for $h=01101001101000$. Here $\hat C_{Ag}\theta=\neg C_{Ag}\neg\theta$ tests for a world satisfying $\theta$ along a finite path of $a$- or $b$-steps, possibly of length zero.

## Depends on

- [The epistemic planning problem](epistemic-planning-problem.md)
- [Elementary cellular automata and Wolfram numbers](../../../TheoryOfComputation/equivalence-of-models/cellular-automata/elementary-cellular-automata-and-wolfram-numbers.md)

## Proof depends on

None.

## Sources

- Sébastien Lê Cong, Sophie Pinchinat and François Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §2 (p. 4781) for the modalities and public actions, §3.1, Example 1 (p. 4782) for the rule, §3.3 just before Theorem 2 (p. 4783) for the word tests, and §§4.1 and 4.3 (p. 4784), Theorem 3 and the construction before Theorem 4, for the target word, action and goal.
