# Syntax constructors and case analysis

Fix a set $F$ of permitted filter classes. For Downward Algebra expressions,
SPARQL patterns and tests allowed by $F$, the following operations on
natural numbers are primitive recursive.

- Given a constructor and its ordered argument codes, return the resulting
  tree code if all arguments are valid in their positions, and zero otherwise.
  This includes the nullary relation symbol, triples, binary operations,
  FILTER and each test.
- Given a tree code and its expected grammar, report whether it is valid.
  On success return a bit set to one, the root tag and the ordered
  codes of the immediate arguments, including name codes at name positions.
  Pad the three argument fields with zeros as needed. On failure return
  zero in all fields.

For each grammar these operations undo one another on valid inputs. Test
validation allows equal variable arguments for equality and requires
distinct arguments for nonequality. Comparing two name codes for equality
and recovering their kinds and indices are primitive recursive as well.

## Depends on

- [Input codes for the Downward Algebra and SPARQL](../input-codes.md)

## Proof depends on

- [Decoding expressions and patterns](decoding.md)

## Expansion

Check the two compositions for each constructor. Verify argument checks
even when an invalid subtree has a legal root tag, and check that literal
subjects are allowed while literal predicates are rejected.

## Sources

The result is derived here from the linked coding conventions.
