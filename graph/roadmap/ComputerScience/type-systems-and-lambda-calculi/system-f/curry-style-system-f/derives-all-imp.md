# Natural deduction with implication and universal quantification

Formulas in a scope
of $n$ variables are System F types, with arrows read as implications. Assumptions form a
finite set, possibly empty. One may use any assumption, introduce an implication by adding
its antecedent to the assumptions for the premise, or apply an implication to its antecedent.
Universal introduction extends the scope by a fresh variable, shifting every assumption.
Universal elimination substitutes any formula of this fragment, even a quantified one, for
the bound variable without capture. These are the only rules.
