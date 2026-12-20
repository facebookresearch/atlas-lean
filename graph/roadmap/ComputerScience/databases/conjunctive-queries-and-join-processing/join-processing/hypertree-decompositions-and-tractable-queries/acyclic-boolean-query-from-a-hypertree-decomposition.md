# An acyclic Boolean query from a hypertree decomposition

Fix $k \ge 1$. Let $Q$ be a Boolean conjunctive query, one whose head contains no variable, over a
database $\mathrm{DB}$ with finite universe $U$, a set of values that contains every value occurring in
$\mathrm{DB}$. The query $Q$ is true on $\mathrm{DB}$ when some substitution
$\theta : \mathrm{var}(Q) \to U$ maps every atom $r_i(\mathbf{u}_i)$ of its body to a fact
$r_i(\mathbf{u}_i)\theta$ of $\mathrm{DB}$; body atoms may contain constants and repeated variables, and
an atom with no variable then asks for that fact itself. Let $\langle T, \chi, \lambda \rangle$ be a
complete hypertree decomposition of $Q$ of width $k$: every atom $A$ of $Q$ has a vertex $p$ with
$\mathrm{var}(A) \subseteq \chi(p)$ and $A \in \lambda(p)$.

Build $Q'$, $\mathrm{DB}'$ and $\mathrm{JT}$ as follows.

- For each vertex $p$ of $T$, take a new relation name $t_p$ of arity $\lvert \chi(p) \rvert$ and a list
  $\mathbf{x}_p$ of the variables of $\chi(p)$, each once. The query $Q'$ is the Boolean conjunctive query
  whose body is the conjunction of the atoms $t_p(\mathbf{x}_p)$ over all vertices $p$ of $T$.
- The database $\mathrm{DB}'$ has universe $U$, and the relation of $t_p$ holds the tuples
  $\mathbf{x}_p\theta$ for the substitutions $\theta : \mathrm{var}(\lambda(p)) \to U$ that map every
  atom of $\lambda(p)$ to a fact of $\mathrm{DB}$. This is the join of the relations of the atoms of
  $\lambda(p)$, projected onto the variables $\chi(p)$, which lie in $\mathrm{var}(\lambda(p))$ by the
  third condition of a hypertree decomposition.
- The tree $\mathrm{JT}$ is $T$ with each vertex $p$ labelled by the atom $t_p(\mathbf{x}_p)$.

Then:

1. $\mathrm{JT}$ is a join tree of $Q'$: its vertices are the atoms of $Q'$, and whenever a variable
   occurs in two atoms, it occurs in every atom on the path of $\mathrm{JT}$ between them; so $Q'$ is
   acyclic;
2. $Q'$ is true on $\mathrm{DB}'$ if and only if $Q$ is true on $\mathrm{DB}$;
3. the encoding of $\langle Q', \mathrm{DB}', \mathrm{JT} \rangle$ has size $O(n^k)$, where $n$ is
   the size of the encoding of $\langle Q, \mathrm{DB}, \langle T, \chi, \lambda \rangle \rangle$.

## Remarks

The source's claims beyond the statement above. The manuscript of Gottlob, Leone and Scarcello states the
existence of such $\langle Q', \mathrm{DB}', \mathrm{JT} \rangle$ for any hypertree decomposition of width
$k$, and adds that it can be computed from
$\langle Q, \mathrm{DB}, \langle T, \chi, \lambda \rangle \rangle$ in logarithmic space (Lemma 4.5,
item 4). Its proof first makes the decomposition complete and then builds $\mathrm{JT}$ with the shape of
$T$, one atom over $\chi(p)$ for each vertex $p$ (proof of Lemma 4.5). The manuscript is unrefereed, and
its published version was not read. Scarcello's survey builds the relation of each vertex $p$ the same
way, as the join of the relations of the atoms of $\lambda(p)$ projected onto $\chi(p)$ (Scarcello, §3.1,
step 1).

## Depends on

- [Hypertree decompositions and hypertree width](hypertree-decompositions-and-hypertree-width.md)
- [Characterizations of acyclic database schemas](../characterizations-of-acyclic-database-schemas.md)
  (acyclicity and join trees)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md) (Boolean
  conjunctive queries; the semantics used here is the one stated above)

## Proof depends on

- [Characterizations of acyclic database schemas](../characterizations-of-acyclic-database-schemas.md)

## Sources

- G. Gottlob, N. Leone and F. Scarcello, *Hypertree decompositions and tractable queries*, Journal of
  Computer and System Sciences 64(3) (2002), 579–627, <https://doi.org/10.1006/jcss.2001.1809> (not read;
  unverified); read in the authors' manuscript arXiv:cs/9812022v1, <https://arxiv.org/abs/cs/9812022v1>,
  in the numbering of that version: §2.1 (conjunctive queries, their answers, Boolean queries and join
  trees) and §4.2, Lemma 4.5 and its proof.
- F. Scarcello, *Query answering exploiting structural properties*, ACM SIGMOD Record 34(3) (2005), 91–99,
  <https://doi.org/10.1145/1084805.1084827>, read in the copy at
  <https://homepages.inf.ed.ac.uk/libkin/dbtheory/scarcello.pdf>: §2 (queries, acyclicity and join trees)
  and §3.1, steps 1 and 2.
