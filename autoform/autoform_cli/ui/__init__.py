"""What the website reads: the graph's data render writes, the project map and the dependency catalog.

No other autoform_cli module imports this package, except
autoform_cli/__main__.py inside the render handler,
and inside the check handler for publication_issues alone
(tests/test_ui_boundary.py); modules here may import any autoform_cli name,
but not each other in a cycle.
check prints render's publication_issues, so a change here to what render
captures, which pages it checks, or its formula warnings changes check's
documented output: update "Validation" in
autoform_cli/reference/validation-and-audit.md and the graph's data page,
autoform_cli/reference/site.md, with it. The tests are in tests/ui/.
"""
