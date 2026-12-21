# Intersect Postings Tests

Number of tests when each visited pair of heads is tested for equality first,
then for order only on inequality. Each three-way comparison contributes two tests
except an equality branch, which contributes one and emits exactly one element.
Thus the output length counts precisely the saved order tests.
